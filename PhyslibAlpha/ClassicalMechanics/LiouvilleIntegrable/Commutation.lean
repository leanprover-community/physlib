/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Evolution
/-!
# Commutation of the Hamiltonian flows

The time maps of the first integrals commute on a compact regular component.

## i. Overview

Let `X` and `Y` be two commuting vector fields. Perturb an integral curve `α` of `X`
to `α + h • Y ∘ α`. Its velocity differs from the prescribed velocity by a term
of order `o(|h|)`, uniformly on a compact level component. The Grönwall estimate
transports this first-order approximation to any fixed positive time. Thus evolving
under `X` takes an integral curve of `Y` to another integral curve of `Y`.
Uniqueness gives commutation, and the time-addition law handles negative times.

## ii. Key results

- `evolution_commute` : the order of the two Hamiltonian evolutions does not matter.

## iii. Table of contents

- A. Commutation on compact regular components

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

The transport estimate is proved in `PhyslibAlpha.Mathematics.Analysis.InvariantFlow`.
-/

@[expose] public section
open Set Filter
open scoped ContDiff Topology NNReal
namespace ClassicalMechanics.LiouvilleIntegrableOn

/-!

## A. Commutation on compact regular components

-/

variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

private lemma evolution_commute_nonneg (i j : Fin d) {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i t (LI.evolution hc j s y) =
      LI.evolution hc j s (LI.evolution hc i t y) := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hK : K ⊆ U := fun _ hz => (connectedComponentIn_subset _ _ hz).1
  obtain ⟨W, hw, hkw, hwu⟩ := exists_compact_between hc LI.isOpen hK
  obtain ⟨L, hL⟩ := LI.lipschitz_velocity hw hwu i
  let α := fun u r => (LI.evolution hc i r (LI.evolution hc j u y)).val
  have ha (u r : ℝ) : HasDerivAt (α u) (LI.velocity (α u r) i) r ∧ α u r ∈ K :=
    ⟨LI.evolution_deriv hc i _ r, Subtype.property _⟩
  have hd (u : ℝ) : HasDerivAt (fun r => α r t) (LI.velocity (α u t) j) u := by
    refine InvariantFlow.hasDerivAt_of_lieBracket_eq_zero hc hkw
      (fun z hz => (LI.contDiffAt_velocity (hK hz) i).of_le (by simp))
      (fun z hz => (LI.contDiffAt_velocity (hK hz) j).of_le (by simp))
      (fun z hz => LI.lieBracket_velocity (hK hz) i j) hL ha ?_ ht
    simpa only [α, evolution_zero] using LI.evolution_deriv hc j y u
  have heq := LI.global_solution_unique hc j
    (α := fun r => α r t)
    (β := fun r => (LI.evolution hc j r (LI.evolution hc i t y)).val)
    (fun r => ⟨hd r, (ha r t).2⟩)
    (fun r => ⟨LI.evolution_deriv hc j _ r, Subtype.property _⟩) (by simp [α])
  exact Subtype.ext (congrFun heq s)

/-- The Hamiltonian flows commute for arbitrary real times on a compact regular component. -/
lemma evolution_commute (i j : Fin d) (t s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i t (LI.evolution hc j s y) =
      LI.evolution hc j s (LI.evolution hc i t y) := by
  rcases le_total 0 t with ht | ht
  · exact LI.evolution_commute_nonneg hc i j ht s y
  · have he := LI.evolution_commute_nonneg hc i j (neg_nonneg.mpr ht) s
      (LI.evolution hc i t y)
    simpa only [← evolution_add, neg_add_cancel, add_neg_cancel, evolution_zero] using
      (congrArg (LI.evolution hc i t) he).symm

end ClassicalMechanics.LiouvilleIntegrableOn
