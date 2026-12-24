/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.DiagramSum
public import PhyslibAlpha.QFT.Wick.Interaction

/-!
# Relabelling slots and vertices in Wick diagrams

Relabel slots and vertices while preserving connected contractions at fixed loop order.

## i. Overview

An exchange of identical slots can reverse which endpoint of a line comes first.
Counting both ends of each internal line removes this ordering dependence. The total
number of internal lines and the number crossing each vertex cut are then invariant.
The diagram sum applies to any group of such exchanges with invariant weights.

## ii. Key results

- `countP_internal_eq` preserves every symmetric test on internal lines.
- `PairingRule.permute_vertices_mem_select` transports contractions along vertex permutations.
- `PairingRule.sum_diagram_weights` groups them by diagram at fixed loop order.

## iii. Table of contents

- A. Counting internal lines
- B. Connected contractions at fixed loop order

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {α : Type} {n : ℕ} {w : Word α n} {p q : Partners w}

/-!
## A. Counting internal lines
-/

/-- Test a line at either endpoint, ignoring lines with an external leg. -/
private def testLine (w : Word α n) (p : Partners w) (f : Fin n × Fin n → Bool)
    (i : Fin w.length) : Bool :=
  match (w.get i).site, (w.get (p i)).site with
  | some a, some b => f (a, b)
  | _, _ => false

private lemma two_mul_countP_internal (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i)
    (f : Fin n × Fin n → Bool) (hs : ∀ a b, f (a, b) = f (b, a)) :
    2 * (internal w p).countP f = (List.finRange w.length).countP (testLine w p f) := by
  have h : testLine w p f ∘ p = testLine w p f := by
    funext i
    simp only [Function.comp_apply, testLine, hi i]
    cases (w.get i).site <;> cases (w.get (p i)).site <;> first | rfl | apply hs
  have count : (internal w p).countP f = (lines w p).countP (testLine w p f) := by
    rw [internal, List.countP_filterMap]
    apply List.countP_congr
    intro i _
    unfold testLine
    cases (w.get i).site <;> cases (w.get (p i)).site <;> exact Iff.rfl
  rw [← (lines_append_partners_perm hi hf).countP_eq, List.countP_append, List.countP_map,
    h, Nat.two_mul, count]

/-- Transport a fixed-point-free involution along a permutation of its slots. -/
lemma permute_pairing (e : Equiv.Perm (Fin w.length)) (hq : ∀ i, q (e i) = e (p i))
    (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i) :
    Function.Involutive q ∧ ∀ i, q i ≠ i := by
  refine ⟨e.forall_congr_right.mp fun i => ?_, e.forall_congr_right.mp fun i => ?_⟩
  · rw [hq, hq, hi i]
  · rw [hq]
    exact e.injective.ne (hf i)

/-- A vertex exchange pulls a symmetric test on internal lines back along the vertex map. -/
lemma countP_internal_map (e : Equiv.Perm (Fin w.length)) (σ : Equiv.Perm (Fin n))
    (he : ∀ i, (w.get (e i)).site = (w.get i).site.map σ) (hq : ∀ i, q (e i) = e (p i))
    (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i)
    (f : Fin n × Fin n → Bool) (hs : ∀ a b, f (a, b) = f (b, a)) :
    (internal w q).countP f = (internal w p).countP (fun x => f (σ x.1, σ x.2)) := by
  obtain ⟨qi, qf⟩ := permute_pairing e hq hi hf
  have perm : ((List.finRange w.length).map e).Perm (List.finRange w.length) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
      (List.nodup_finRange _)).mpr
    intro i
    simp [List.mem_map, e.surjective i]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_countP_internal qi qf f hs, two_mul_countP_internal hi hf _
      (fun a b => hs (σ a) (σ b)),
    ← perm.countP_eq (testLine w q f), List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply, testLine, hq, he]
  cases (w.get i).site <;> cases (w.get (p i)).site <;> rfl

/-- A slot permutation preserving the sites leaves all unoriented edge counts unchanged. -/
lemma countP_internal_eq (e : Equiv.Perm (Fin w.length))
    (he : ∀ i, (w.get (e i)).site = (w.get i).site) (hq : ∀ i, q (e i) = e (p i))
    (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i)
    (f : Fin n × Fin n → Bool) (hs : ∀ a b, f (a, b) = f (b, a)) :
    (internal w q).countP f = (internal w p).countP f := by
  exact countP_internal_map e 1 (fun i => by simpa using he i) hq hi hf f hs

/-!
## B. Connected contractions at fixed loop order
-/

/-- Pull a cut back along a vertex permutation and sort it in vertex order. -/
private lemma pullback_cut (σ : Equiv.Perm (Fin n)) {s : List (Fin n)}
    (hs : s.Sublist (List.finRange n)) :
    ∃ t : List (Fin n), t.Sublist (List.finRange n) ∧ t.length = s.length ∧
      ∀ i, i ∈ t ↔ σ i ∈ s := by
  let t := (List.finRange n).filter fun i => decide (σ i ∈ s)
  have ht : ∀ i, i ∈ t ↔ σ i ∈ s := by simp [t]
  refine ⟨t, List.filter_sublist, ?_, ht⟩
  have perm : (t.map σ).Perm s := by
    apply (List.perm_ext_iff_of_nodup
      (((List.nodup_finRange n).filter _).map σ.injective)
      ((List.nodup_finRange n).sublist hs)).mpr
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp [List.mem_map]
  simpa using perm.length_eq

namespace PairingRule

variable {r : PairingRule α} {ℓ : ℕ}

/-- Transport connected contractions along compatible slot and vertex permutations.
Pulling each cut back along σ preserves the number of lines crossing it. -/
lemma permute_vertices_mem_select (e : Equiv.Perm (Fin w.length)) (σ : Equiv.Perm (Fin n))
    (site : ∀ i, (w.get (e i)).site = (w.get i).site.map σ)
    (allowed : ∀ i j, r.allowed w (e i) (e j) = r.allowed w i j)
    (hq : ∀ i, q (e i) = e (p i)) (hp : p ∈ r.select ℓ w) : q ∈ r.select ℓ w := by
  obtain ⟨⟨hi, hf, ha⟩, ⟨hn, hl⟩, hc⟩ := mem_select.mp hp
  obtain ⟨qi, qf⟩ := permute_pairing e hq hi hf
  have count := countP_internal_map e σ site hq hi hf
  have len := count (fun _ => true) (fun _ _ => rfl)
  rw [List.countP_true] at len
  refine mem_select.mpr ⟨⟨qi, qf, ?_⟩, ⟨hn, by rw [len, hl]⟩, ?_⟩
  · refine e.forall_congr_right.mp fun i => ?_
    rw [hq, allowed]
    exact ha i
  · rw [connected_iff] at hc ⊢
    intro s hs h₀ h₁
    obtain ⟨t, ht, len', mem⟩ := pullback_cut σ hs
    have cross := hc t ht (by simpa [← List.length_eq_zero_iff, len'] using h₀)
      (by rwa [len'])
    have h := count (fun edge => decide (edge.1 ∈ s) != decide (edge.2 ∈ s))
      (fun _ _ => bne_comm)
    simp only [← bne_iff_ne, ← List.countP_pos_iff, mem] at cross ⊢
    rwa [h]

/-- Exchanging identical slots at a fixed site preserves every connected contraction sector. -/
lemma permute_mem_select (e : Equiv.Perm (Fin w.length))
    (he : ∀ i, w.get (e i) = w.get i) (hq : ∀ i, q (e i) = e (p i))
    (hp : p ∈ r.select ℓ w) : q ∈ r.select ℓ w := by
  exact permute_vertices_mem_select e 1 (fun i => by rw [he]; simp)
    (fun i j => by rw [allowed, he, he, allowed]) hq hp

variable {G : Type} [Group G] (ρ : G →* Equiv.Perm (Fin w.length))

/-- A group preserving the slot labels acts on the selected contractions. -/
lemma relabel_mem_select (he : ∀ g i, w.get (ρ g i) = w.get i)
    (hp : p ∈ r.select ℓ w) (g : G) : relabel ρ g p ∈ r.select ℓ w :=
  permute_mem_select (ρ g) (he g) (fun i => by simp [relabel]) hp

/-- At fixed loop order, sum over representatives under exchanges of identical slots. -/
lemma sum_diagram_weights [Fintype G] {K : Type} [Field K] [CharZero K]
    (he : ∀ g i, w.get (ρ g i) = w.get i) (weight : Partners w → K)
    (hw : ∀ p ∈ r.select ℓ w, ∀ g, weight (relabel ρ g p) = weight p) :
    (∑ p ∈ (r.select ℓ w).toFinset, weight p) / (Fintype.card G : K) =
      ∑ p ∈ diagramRepresentatives ρ (r.select ℓ w), weight p / symmetryFactor ρ p :=
  Wick.sum_diagram_weights ρ _ weight (fun _ hp => relabel_mem_select ρ he hp) hw

end PairingRule

end QFT.Wick
