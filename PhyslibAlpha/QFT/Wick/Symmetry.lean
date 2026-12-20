/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.GroupTheory.GroupAction.Quotient
public import PhyslibAlpha.QFT.Wick.Graph

/-!
# Symmetry factors of Wick diagrams

Compute the relabellings of a partner map and count those preserving the set of pairs.

## i. Overview

Take the allowed permutations of slots, for example interchanges of identical insertions
and of equal fields within each insertion, keeping named external legs fixed. Their action
on a partner map is conjugation. Its orbit represents the unlabelled diagram.
For a faithful permutation representation the stabilizer counts diagram automorphisms.
The formulas also apply to actions with a kernel, counting group elements with multiplicity.
For a Wick word `w`, use `Fin w.length` as the type of slots and `Partners w` for the map.

For a full pairing, forgetting positions gives the multiset of unordered field pairs
described in Physlib's `QFT/PerturbationTheory/FeynmanDiagrams/API-map.md`.
Field-preserving relabellings preserve that multiset. Fixing external legs and moving
vertices as units can distinguish diagrams with the same multiset.

## ii. Key results

- `card_diagram_mul_symmetryFactor` counts all allowed relabellings.
- `diagram_weight` reduces a normalized sum of invariant weights to one representative.

## iii. Table of contents

- A. Relabelling slots
- B. Symmetry factors and weights

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

/-!
## A. Relabelling slots
-/

variable {G ι : Type} [Group G] (ρ : G →* Equiv.Perm ι)

/-- Relabel both ends of each line by the same permutation. -/
def relabel (g : G) (p : ι → ι) (i : ι) := ρ g (p ((ρ g)⁻¹ i))

lemma relabel_one (p : ι → ι) : relabel ρ 1 p = p := by
  funext i
  simp [relabel]

lemma relabel_mul (g h : G) (p : ι → ι) :
    relabel ρ (g * h) p = relabel ρ g (relabel ρ h p) := by
  funext i
  simp [relabel]

/-- A relabelling preserves a pairing exactly when it commutes with its partner map. -/
lemma relabel_eq_self_iff (g : G) (p : ι → ι) :
    relabel ρ g p = p ↔ ∀ i, ρ g (p i) = p (ρ g i) := by
  constructor
  · intro h i
    simpa [relabel] using congrFun h (ρ g i)
  · intro h
    funext i
    simpa [relabel] using h ((ρ g)⁻¹ i)

/-- Conjugation on partner maps, local to the choice of allowed relabellings. -/
@[instance_reducible] def relabelAction : MulAction G (ι → ι) where
  smul := relabel ρ
  one_smul := relabel_one ρ
  mul_smul := relabel_mul ρ

variable [Fintype G] [Fintype ι] [DecidableEq ι] (p : ι → ι)

/-- All distinct labellings of one diagram. -/
def diagram := Finset.univ.image fun g => relabel ρ g p

lemma mem_diagram (q : ι → ι) : q ∈ diagram ρ p ↔ ∃ g, relabel ρ g p = q := by
  simp [diagram]

/-- Two representatives give the same diagram exactly when related by a relabelling. -/
lemma diagram_eq_iff (q : ι → ι) : diagram ρ q = diagram ρ p ↔ q ∈ diagram ρ p := by
  let := relabelAction ρ
  have h (a b : ι → ι) : b ∈ diagram ρ a ↔ b ∈ MulAction.orbit G a :=
    mem_diagram ρ a b
  constructor
  · intro e
    rw [← e, h]
    exact MulAction.mem_orbit_self _
  · intro e
    ext b
    rw [h, h, MulAction.orbit_eq_iff.mpr ((h p q).mp e)]

/-!
## B. Symmetry factors and weights
-/

/-- Number of allowed group elements preserving the contraction. -/
def symmetryFactor := (Finset.univ.filter fun g => relabel ρ g p = p).card

/-- Orbit size times stabilizer order equals the order of the relabelling group. -/
lemma card_diagram_mul_symmetryFactor :
    (diagram ρ p).card * symmetryFactor ρ p = Fintype.card G := by
  let := relabelAction ρ
  have ho (q : ι → ι) : q ∈ diagram ρ p ↔ q ∈ MulAction.orbit G p := mem_diagram ρ p q
  have hs (g : G) : g ∈ (Finset.univ.filter fun h => relabel ρ h p = p) ↔
      g ∈ (MulAction.stabilizer G p : Set G) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  let := Fintype.ofFinset _ ho
  let := Fintype.ofFinset _ hs
  rw [symmetryFactor, ← Fintype.card_ofFinset _ ho, ← Fintype.card_ofFinset _ hs]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G p

lemma card_diagram_pos : 0 < (diagram ρ p).card := by
  apply Finset.card_pos.mpr
  exact ⟨_, (mem_diagram ρ p _).mpr ⟨1, rfl⟩⟩

lemma symmetryFactor_pos : 0 < symmetryFactor ρ p := by
  have h := card_diagram_mul_symmetryFactor ρ p
  exact (Nat.mul_pos_iff_of_pos_left (card_diagram_pos ρ p)).mp (h.symm ▸ Fintype.card_pos)

/-- The symmetry factor depends only on the unlabelled diagram. -/
lemma symmetryFactor_eq_of_mem {q : ι → ι} (hq : q ∈ diagram ρ p) :
    symmetryFactor ρ q = symmetryFactor ρ p := by
  apply Nat.eq_of_mul_eq_mul_left (card_diagram_pos ρ p)
  rw [card_diagram_mul_symmetryFactor, ← (diagram_eq_iff ρ p q).mpr hq,
    card_diagram_mul_symmetryFactor]

/-- The normalized contribution of an orbit with invariant weight. -/
lemma diagram_weight {K : Type} [Field K] [CharZero K] (weight : (ι → ι) → K)
    (hw : ∀ g, weight (relabel ρ g p) = weight p) :
    (∑ q ∈ diagram ρ p, weight q) / (Fintype.card G : K) = weight p / symmetryFactor ρ p := by
  have h := card_diagram_mul_symmetryFactor ρ p
  have hn := (card_diagram_pos ρ p).ne'
  have he (q) (hq : q ∈ diagram ρ p) : weight q = weight p := by
    obtain ⟨g, rfl⟩ := (mem_diagram ρ p q).mp hq
    exact hw g
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, ← h, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn)]

end QFT.Wick
