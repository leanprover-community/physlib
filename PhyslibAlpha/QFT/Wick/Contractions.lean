/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Data.List.Sublists
public import PhyslibAlpha.QFT.Wick.Pairing
public import PhyslibAlpha.QFT.Wick.Word

/-!
# Connected contractions at fixed loop order

Select connected pairings by the number of internal lines and interaction vertices.

## i. Overview

An internal line joins two interaction sites. A connected graph crosses
every nontrivial cut. Counting the internal lines then determines the loop order.

## ii. Key results

- `mem_contractions` characterizes all selected partner maps.
- `trees_nodup` rules out repeated labelled trees.

## iii. Table of contents

- A. Lines and cuts
- B. Loop order and tree selection

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {α : Type} {n : ℕ}

/-!
## A. Lines and cuts
-/

/-- Pick the earlier slot in the word to represent each unoriented line once. -/
def lines (w : Word α n) (p : Partners w) :=
  (List.finRange w.length).filter (fun i => decide (i < p i))

lemma line_once {w : Word α n} {p : Partners w} (hi : Function.Involutive p)
    (hf : ∀ i, p i ≠ i) (i : Fin w.length) :
    p i ∈ lines w p ↔ i ∉ lines w p := by
  simp only [lines, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hi i]
  exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) (hf i)⟩

section
variable {w : Word α n} {p : Partners w}

/-- The earlier endpoints and their partners partition the positions of the Wick word. -/
lemma lines_append_partners_perm (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i) :
    ((lines w p) ++ (lines w p).map p).Perm (List.finRange w.length) := by
  have hn : (lines w p).Nodup := (List.nodup_finRange _).filter _
  have hd : ((lines w p) ++ (lines w p).map p).Nodup := by
    refine List.nodup_append'.mpr ⟨hn, hn.map hi.injective, ?_⟩
    intro i h m
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp m
    exact (line_once hi hf j).mp h hj
  apply (List.perm_ext_iff_of_nodup hd (List.nodup_finRange _)).mpr
  intro i
  rw [List.mem_append, iff_true_intro (List.mem_finRange i), iff_true]
  exact or_iff_not_imp_left.mpr fun h =>
    List.mem_map.mpr ⟨p i, (line_once hi hf i).mpr h, hi i⟩

lemma two_mul_length_lines (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i) :
    2 * (lines w p).length = w.length := by
  simpa [Nat.two_mul] using (lines_append_partners_perm hi hf).length_eq

end

/-- Internal vertex pairs, with repeated edges counted separately. -/
def internal (w : Word α n) (p : Partners w) : List (Fin n × Fin n) :=
  (lines w p).filterMap fun i => do
    let a ← (w.get i).site
    let b ← (w.get (p i)).site
    return (a, b)

/-- No proper nonempty subset of vertices is isolated. -/
def connected (edges : List (Fin n × Fin n)) : Bool :=
  (List.finRange n).sublists.all fun s =>
    s.isEmpty || decide (s.length = n) ||
      edges.any (fun e => decide (e.1 ∈ s) != decide (e.2 ∈ s))

lemma connected_iff (es : List (Fin n × Fin n)) :
    connected es = true ↔ ∀ s, List.Sublist s (List.finRange n) →
      s ≠ [] → s.length ≠ n → ∃ e ∈ es, decide (e.1 ∈ s) ≠ decide (e.2 ∈ s) := by
  simp only [connected, List.all_eq_true, List.mem_sublists, Bool.or_eq_true,
    List.isEmpty_iff, decide_eq_true_eq, List.any_eq_true, bne_iff_ne]
  grind

/-!
## B. Loop order and tree selection
-/

/-- Check connectivity and count independent loops, excluding the empty vacuum. -/
def atLoopOrder (ℓ : ℕ) (w : Word α n) (p : Partners w) : Bool :=
  decide (0 < n ∧ (internal w p).length + 1 = n + ℓ) && connected (internal w p)

/-- Connected Wick contractions at loop order ℓ. The vacuum without insertions
is excluded even if the edge-count equality happens to hold. -/
def contractions (ok : α → α → Bool) (ℓ : ℕ) (w : Word α n) : List (Partners w) :=
  (pairings (compatible ok w)).filter (atLoopOrder ℓ w)

lemma mem_contractions {ok : α → α → Bool} {w : Word α n} {p : Partners w} {ℓ : ℕ} :
    p ∈ contractions ok ℓ w ↔ (Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
      ∀ i, compatible ok w i (p i) = true) ∧
      (0 < n ∧ (internal w p).length + 1 = n + ℓ) ∧ connected (internal w p) = true := by
  simp only [contractions, atLoopOrder, List.mem_filter, mem_pairings, Bool.and_eq_true,
    decide_eq_true_eq]

lemma contractions_nodup (ok : α → α → Bool) (ℓ : ℕ) (w : Word α n) : (contractions ok ℓ w).Nodup :=
  (pairings_nodup _).filter _

/-- Connected labelled Wick contractions contributing to the tree sector. -/
def trees (ok : α → α → Bool) (w : Word α n) := contractions ok 0 w

lemma mem_trees {ok : α → α → Bool} {w : Word α n} {p : Partners w} :
    p ∈ trees ok w ↔ (Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
      ∀ i, compatible ok w i (p i) = true) ∧
      (internal w p).length + 1 = n ∧ connected (internal w p) = true := by
  rw [trees, mem_contractions, Nat.add_zero]
  grind

lemma trees_nodup (ok : α → α → Bool) (w : Word α n) : (trees ok w).Nodup :=
  contractions_nodup ok 0 _

end QFT.Wick
