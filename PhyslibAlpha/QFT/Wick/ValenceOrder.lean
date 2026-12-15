/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Valence

/-!
# Coupling order from the species of internal lines

## i. Overview

Mark a set of fields closed under contraction. Each marked internal line uses
two marked slots and each marked external insertion uses one vertex slot.
When the sum of the local coupling order and marked valence is two, the
unmarked internal lines fix the total order at every loop order.

## ii. Key results

- `species_valence` counts the marked vertex slots.
- `coupling_order` relates total degree to unmarked internal lines.
- `tree_leading_order` gives the tree selection rule with unmarked observables.

## iii. Table of contents

- A. Species incidences
- B. Coupling order

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick.PairingRule

open CutParity
variable {α : Type} {n ℓ : ℕ} {r : PairingRule α} {species : α → Bool}
    {e : List α} {V : Fin n → List α} {p : Partners (word e V)}

/-!
## A. Species incidences
-/

/-- Count the internal lines of one species, including self-contractions. -/
def internalCount (w : Word α n) (p : Partners w) (species : α → Bool) :=
  inside w p species Option.isSome

private lemma external_crossings {w : Word α n} {q : Partners w}
    (hp : q ∈ r.select ℓ w) (hs : Preserves r species) :
    crossings w q species Option.isSome = ports w species Option.isNone := by
  rw [count_eq hp hs]
  have ok := (mem_select.mp hp).1.2.2
  unfold crossings inside
  induction lines w q with
  | nil => simp
  | cons i l ih =>
    have a := ok i
    cases hx : (w.get i).site <;> cases hy : (w.get (q i)).site <;>
      simp [-List.get_eq_getElem, List.countP_cons, allowed, hx, hy] at a ih ⊢ <;> omega

/-- Marked vertex slots consist of both ends of each marked bulk line and
one end for each marked observable. -/
lemma species_valence (hp : p ∈ r.select ℓ (word e V)) (hs : Preserves r species) :
    (∑ i, (V i).countP species) =
      2 * internalCount (word e V) p species + e.countP species := by
  have h := count_eq hp hs Option.isSome
  rw [external_crossings hp hs] at h
  have side : (Option.isSome : Option (Fin n) → Bool) = vertices (fun _ => true) := by
    funext x
    cases x <;> rfl
  have h₁ : ports (word e V) species Option.isSome = ∑ i, (V i).countP species := by
    rw [side, ports_vertices]
    simp [Fin.sum_univ_def]
  have h₂ : ports (word e V) species Option.isNone = e.countP species := by
    simp [ports, word, List.countP_flatMap, Function.comp_def]
  rw [h₁, h₂] at h
  exact h

/-- The two complementary counts partition the internal graph. -/
lemma internalCount_add (w : Word α n) (q : Partners w) (species : α → Bool) :
    internalCount w q species + internalCount w q (fun x => !species x) =
      (internal w q).length := by
  unfold internalCount inside internal
  induction lines w q with
  | nil => simp
  | cons i l ih =>
    cases hx : (w.get i).site <;> cases hy : (w.get (q i)).site <;>
      cases hz : species (w.get i).field <;>
      simp [-List.get_eq_getElem, hx, hy, hz] at ih ⊢ <;> omega

/-!
## B. Coupling order
-/

variable {d : Fin n → ℕ}

/-- At fixed loop order and fixed external content the degree rises by two
for each internal line outside the chosen species. -/
lemma coupling_order (hp : p ∈ r.select ℓ (word e V)) (hs : Preserves r species)
    (hd : ∀ i, d i + (V i).countP species = 2) :
    (∑ i, d i) + e.countP species + 2 * ℓ =
      2 + 2 * internalCount (word e V) p (fun x => !species x) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd i)
  rw [Finset.sum_add_distrib, species_valence hp hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have a := internalCount_add (word e V) p species
  have b := (mem_select.mp hp).2.1.2
  omega

/-- A tree with unmarked observables starts at order two. The leading
sector contains precisely the trees with only marked internal lines. -/
lemma tree_leading_order (hp : p ∈ r.select 0 (word e V)) (hs : Preserves r species)
    (he : ∀ x ∈ e, species x = false) (hd : ∀ i, d i + (V i).countP species = 2) :
    (∑ i, d i) = 2 + 2 * internalCount (word e V) p (fun x => !species x) := by
  have hz : e.countP species = 0 := List.countP_eq_zero.mpr (by simpa using he)
  simpa [hz] using coupling_order hp hs hd

/-- A candidate below the minimum order or in the wrong parity class
has no selected contraction. -/
lemma select_eq_nil_of_order (r : PairingRule α) (hs : Preserves r species)
    (hd : ∀ i, d i + (V i).countP species = 2)
    (h : ¬ ∃ k : ℕ, (∑ i, d i) + e.countP species + 2 * ℓ = 2 + 2*k) :
    r.select ℓ (word e V) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hp => h ⟨_, coupling_order hp hs hd⟩

end QFT.Wick.PairingRule
