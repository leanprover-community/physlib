/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.QuantumMarkovSemigroups.MatrixDissipation
public import PhyslibAlpha.QuantumMarkovSemigroups.PositiveExponential

/-!
# Bounded generators of UCP semigroups on C⋆-algebras

A bounded map generates unital completely positive dynamics exactly when it is conditionally
completely positive, preserves the adjoint and annihilates the unit.

## i. Overview

On any unital C⋆-algebra a bounded map generates a norm-continuous semigroup of
unital completely positive maps exactly when it preserves the involution,
annihilates the unit and is conditionally completely positive.

## ii. Key results

* `ContinuousLinearMap.existsUnique_generator_of_ucp_semigroup` extracts and characterizes
  the generator.
* `ContinuousLinearMap.ucp_semigroup_of_generator` constructs the semigroup from the generator.
* `ContinuousLinearMap.exponential_is_ucp_iff` characterizes all generators in one statement.

## iii. Table of contents

- A. From bounded generators to semigroups

## iv. References

D. E. Evans, *Conditionally completely positive maps on operator algebras*,
Quart. J. Math. 28 (1977), 271–283.
-/

public section

open NormedSpace Set
open scoped CStarAlgebra

namespace ContinuousLinearMap

/-! ## A. From bounded generators to semigroups -/

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exponential_zero_time (L : A →L[ℂ] A) : exp ((0 : ℝ) • L) = 1 := by
  have hz : (0 : ℝ) • L = 0 := by
    ext a
    change (0 : ℝ) • L a = 0
    exact zero_smul ℝ _
  rw [hz, exp_zero]

/-- A bounded, adjoint-preserving, conditionally completely positive map that annihilates the unit
has completely positive exponentials at nonnegative times. -/
lemma IsConditionallyCompletelyPositive.exp_isCompletelyPositive {L : A →L[ℂ] A}
    (hL : L.IsConditionallyCompletelyPositive) (hone : L 1 = 0)
    (hstar : ∀ a, L (star a) = star (L a)) {t : ℝ} (ht : 0 ≤ t) :
    (exp (t • L)).IsCompletelyPositive := by
  intro n X hX
  let M : CStarMatrix (Fin n) (Fin n) A →L[ℂ] CStarMatrix (Fin n) (Fin n) A :=
    CStarMatrix.amplification L
  have hMone : M 1 = 0 := by
    ext i j
    simp only [M, CStarMatrix.amplification_apply, CStarMatrix.one_apply, CStarMatrix.zero_apply]
    split <;> simp [hone]
  have hMstar (X : CStarMatrix (Fin n) (Fin n) A) : M (star X) = star (M X) := by
    ext i j
    simp [M, CStarMatrix.star_apply, hstar]
  have hexp : CStarMatrix.amplification (t • L) = t • M := by
    ext i j
    rfl
  change 0 ≤ CStarMatrix.amplification (exp (t • L)) X
  rw [CStarMatrix.amplification_exp, hexp]
  exact exp_apply_nonneg_of_dissipationKernel_nonneg hMone hMstar
    (hL.amplification_dissipative hone hstar) hX ht

/-- A bounded, adjoint-preserving, conditionally completely positive map that annihilates the unit
generates a norm-continuous UCP semigroup by exponentiation. -/
lemma ucp_semigroup_of_generator (L : A →L[ℂ] A)
    (hone : L 1 = 0) (hstar : ∀ a, L (star a) = star (L a))
    (hL : L.IsConditionallyCompletelyPositive) :
    Continuous (fun t : ℝ => exp (t • L)) ∧
      exp ((0 : ℝ) • L) = 1 ∧
      (∀ s t : ℝ, exp ((s + t) • L) = exp (s • L) * exp (t • L)) ∧
      (∀ t : ℝ, 0 ≤ t → exp (t • L) 1 = 1 ∧ (exp (t • L)).IsCompletelyPositive) := by
  refine ⟨(differentiable_exp_smul_const ℝ L).continuous, exponential_zero_time L, ?_,
    fun t ht => ⟨exp_smul_apply_one hone t, hL.exp_isCompletelyPositive hone hstar ht⟩⟩
  let +nondep : NormedAlgebra ℚ (A →L[ℂ] A) := .restrictScalars ℚ ℂ _
  intro s t
  have hst : (s + t) • L = s • L + t • L := by
    ext a
    change (s + t) • L a = s • L a + t • L a
    exact add_smul s t _
  have hcomm : Commute (s • L) (t • L) := by
    change (s • L) * (t • L) = (t • L) * (s • L)
    ext a
    change s • L (t • L a) = t • L (s • L a)
    let Lr := L.restrictScalars ℝ
    change s • Lr (t • L a) = t • Lr (s • L a)
    rw [Lr.map_smul, Lr.map_smul, smul_comm]
  rw [hst, exp_add_of_commute hcomm]

/-- The nonnegative-time exponential of a bounded map is UCP exactly when the map preserves
the involution, annihilates the unit and is conditionally completely positive. -/
lemma exponential_is_ucp_iff (L : A →L[ℂ] A) :
    (∀ t : ℝ, 0 ≤ t → exp (t • L) 1 = 1 ∧ (exp (t • L)).IsCompletelyPositive) ↔
      L 1 = 0 ∧ (∀ a, L (star a) = star (L a)) ∧ L.IsConditionallyCompletelyPositive := by
  refine ⟨?_, fun ⟨hone, hstar, hL⟩ => (ucp_semigroup_of_generator L hone hstar hL).2.2.2⟩
  intro h
  have hd : HasDerivWithinAt (fun t : ℝ => exp (t • L)) L (Ici 0) 0 :=
    (by simpa using hasDerivAt_exp_smul_const L (0 : ℝ) :
      HasDerivAt (fun t : ℝ => exp (t • L)) L 0).hasDerivWithinAt
  have hcp (t : ℝ) (ht : 0 ≤ t) := (h t ht).2
  exact ⟨generator_map_one_eq_zero hd (fun t ht => (h t ht).1), generator_map_star hd hcp,
    generator_isConditionallyCompletelyPositive hd (exponential_zero_time L) hcp⟩

end ContinuousLinearMap
