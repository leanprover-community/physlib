/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.CutParity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Valence and coupling order in connected Wick diagrams

## i. Overview

A vertex of degree d contributes d − 2 to the number of external legs
plus twice the loop order minus two. A quadratic insertion leaves this
count unchanged. A coupling order that charges each such insertion gives
a finite bound on the expansion order.

## ii. Key results

- `valence` counts all slots, including the two ends of a self-contraction.
- `valence_budget` bounds the vertex count at fixed coupling order.
- `valence_excess` allows any number of quadratic insertions.

## iii. Table of contents

- A. Incidences and internal lines
- B. Selection before enumeration

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick.PairingRule

open CutParity
variable {α : Type} {n ℓ : ℕ} {r : PairingRule α}
    {e : List α} {V : Fin n → List α} {p : Partners (word e V)}

/-!
## A. Incidences and internal lines
-/

private lemma split_lines {w : Word α n} {q : Partners w} (h : q ∈ r.select ℓ w) :
    (lines w q).length = (internal w q).length + w.countP (fun x => x.site.isNone) := by
  have he := count_eq h (species := fun _ => true) (by intro x y _; rfl) Option.isNone
  simp only [ports, inside, crossings, Bool.true_and] at he
  rw [he]
  have ok := (mem_select.mp h).1.2.2
  unfold internal
  induction lines w q with
  | nil => simp
  | cons i l ih =>
    have a := ok i
    cases hx : (w.get i).site <;> cases hy : (w.get (q i)).site <;>
      simp [-List.get_eq_getElem, allowed, hx, hy] at a ih ⊢ <;> omega

/-- Each external insertion accounts for one line outside the internal graph. -/
lemma length_lines (hp : p ∈ r.select ℓ (word e V)) :
    (lines (word e V) p).length = (internal (word e V) p).length + e.length := by
  rw [split_lines hp]
  simp [word, List.countP_flatMap, Function.comp_def]

/-- Count the vertex endpoints of the internal and external lines separately. -/
lemma valence_internal (hp : p ∈ r.select ℓ (word e V)) :
    (∑ i, (V i).length) = e.length + 2 * (internal (word e V) p).length := by
  obtain ⟨hi, hf, _⟩ := (mem_select.mp hp).1
  have h := two_mul_length_lines hi hf
  have len : (word e V).length = e.length + ∑ i, (V i).length := by
    simp [word, List.length_flatMap, Fin.sum_univ_def]
  rw [length_lines hp, len] at h
  omega

/-- The incidence identity without a lower bound on the vertex valences. -/
lemma valence (hp : p ∈ r.select ℓ (word e V)) :
    (∑ i, (V i).length) + 2 = e.length + 2 * (n + ℓ) := by
  have h := (mem_select.mp hp).2.1.2
  rw [valence_internal hp]
  omega

/-- The signed excess formula includes the negative contributions of
zero-valent and one-valent monomials. -/
lemma valence_signed (hp : p ∈ r.select ℓ (word e V)) :
    (∑ i, ((V i).length - 2 : ℤ)) = (e.length : ℤ) + 2 * ℓ - 2 := by
  have h := congrArg (fun t : ℕ => (t : ℤ)) (valence hp)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  omega

/-!
## B. Selection before enumeration
-/

/-- Failure of the incidence identity rules out the entire ordered word. -/
lemma select_eq_nil_of_valence (r : PairingRule α)
    (h : (∑ i, (V i).length) + 2 ≠ e.length + 2 * (n + ℓ)) :
    r.select ℓ (word e V) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hp => h (valence hp)

/-- A single valence fixes the number of insertions unless it is two. -/
lemma valence_uniform (hp : p ∈ r.select ℓ (word e V)) {d : ℕ}
    (hv : ∀ i, (V i).length = d) : n*d + 2 = e.length + 2*(n+ℓ) := by
  simpa [hv] using valence hp

/-- Quadratic insertions drop out of the total excess over valence two. -/
lemma valence_excess (hp : p ∈ r.select ℓ (word e V))
    (hv : ∀ i, 2 ≤ (V i).length) :
    (∑ i, ((V i).length - 2)) + 2 = e.length + 2 * ℓ := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => Nat.sub_add_cancel (hv i))
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := valence hp
  omega

/-- A local order d may pay for low-valence insertions. In particular a
quadratic vertex costs at least one power, while cubic vertices can cost zero. -/
lemma valence_budget (hp : p ∈ r.select ℓ (word e V)) {d : Fin n → ℕ}
    (hv : ∀ i, 3 ≤ (V i).length + d i) :
    n + 2 ≤ e.length + 2 * ℓ + ∑ i, d i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := valence hp
  omega

/-- With no linear or quadratic vertices, the cubic theory saturates the bound. -/
lemma vertex_bound (hp : p ∈ r.select ℓ (word e V))
    (hv : ∀ i, 3 ≤ (V i).length) : n + 2 ≤ e.length + 2 * ℓ := by
  simpa using valence_budget hp (d := fun _ => 0) (by simpa using hv)

/-- Count only the vertices of valence at least three, irrespective of
how many quadratic terms occur along their lines. -/
lemma branching_bound (hp : p ∈ r.select ℓ (word e V))
    (hv : ∀ i, 2 ≤ (V i).length) :
    (Finset.univ.filter fun i => 3 ≤ (V i).length).card + 2 ≤ e.length + 2 * ℓ := by
  rw [← valence_excess hp hv, Finset.card_filter]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

/-- Order truncation with an independent bound on the total coupling degree. -/
lemma select_eq_nil_of_budget (r : PairingRule α) {d : Fin n → ℕ} {D : ℕ}
    (hv : ∀ i, 3 ≤ (V i).length + d i) (hd : (∑ i, d i) ≤ D)
    (hn : e.length + 2 * ℓ + D < n + 2) : r.select ℓ (word e V) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have := valence_budget hq hv
  omega

end QFT.Wick.PairingRule
