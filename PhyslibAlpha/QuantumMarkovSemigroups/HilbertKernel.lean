/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import PhyslibAlpha.QuantumMarkovSemigroups.MatrixDissipation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Operator-valued kernels of bounded generators

Complete positivity on `B(H)` is tested by Gram sums of vectors.

## i. Overview

For maps into the bounded operators on a Hilbert space, positivity of a Gram kernel
can be expressed through scalar quadratic forms. Rank-one operators convert algebraic
conditional complete positivity into the corresponding Hilbert-space condition.

Adapted from `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/Stinespring/Converse.lean`
at `6bdd7cb48`.

## ii. Key results

* `ContinuousLinearMap.isCompletelyPositive_of_re_inner_gram_nonneg` proves complete
  positivity from all scalar Gram tests.
* `ContinuousLinearMap.IsConditionallyCompletelyPositive.re_inner_gram_nonneg_of_sum_eq_zero`
  is the conditional Gram test for the generator.

## iii. Table of contents

- A. Scalar Gram tests

## iv. References

D. E. Evans, *Conditionally completely positive maps on operator algebras*,
Quart. J. Math. 28 (1977), 271–283.
-/

public section

open InnerProductSpace
open scoped CStarAlgebra InnerProductSpace

namespace ContinuousLinearMap

/-! ## A. Scalar Gram tests -/

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An adjoint-preserving bounded map into `B(H)` is completely positive if its Gram
kernel is positive on all finite families of vectors. -/
lemma isCompletelyPositive_of_re_inner_gram_nonneg (J : A →L[ℂ] (H →L[ℂ] H))
    (hstar : ∀ a, J (star a) = star (J a))
    (hJ : ∀ (n : ℕ) (a : Fin n → A) (v : Fin n → H),
      0 ≤ (∑ i, ∑ j, ⟪v i, J (star (a i) * a j) (v j)⟫_ℂ).re) :
    J.IsCompletelyPositive := by
  intro n M hM
  obtain ⟨X, rfl⟩ := CStarMatrix.exists_eq_star_mul_self_of_nonneg hM
  let G := (star X * X).map J
  have hentry (i j : Fin n) : G i j = ∑ k, J (star (X k i) * X k j) := by
    simp [G, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum]
  have hG : IsSelfAdjoint G := by
    apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.star_apply, hentry, hentry, star_sum]
    simp only [← hstar, star_mul, star_star]
  apply CStarMatrix.nonneg_of_sum_star_mul_mul_nonneg hG
  intro b
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v => ?_⟩
  · rw [IsSelfAdjoint, star_sum]
    simp_rw [star_sum, star_mul, star_star, ← CStarMatrix.star_apply,
      hG.star_eq, mul_assoc]
    rw [Finset.sum_comm]
  · have hpos : 0 ≤ ∑ k, (∑ i, ∑ j,
        ⟪b i v, J (star (X k i) * X k j) (b j v)⟫_ℂ).re :=
      Finset.sum_nonneg fun k _ => hJ n (fun i => X k i) (fun i => b i v)
    change 0 ≤ (⟪(∑ i, ∑ j, star (b i) * G i j * b j) v, v⟫_ℂ).re
    have horient (x y : H) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) x y
    rw [horient]
    simp_rw [sum_apply, inner_sum, mul_assoc, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      hentry, sum_apply, inner_sum, Complex.re_sum]
    simp only [Complex.re_sum] at hpos
    refine hpos.trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A conditionally completely positive generator on `B(H)` has nonnegative Gram
values for families satisfying `∑ i, a i (v i) = 0`. -/
lemma IsConditionallyCompletelyPositive.re_inner_gram_nonneg_of_sum_eq_zero
    {L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} (hL : L.IsConditionallyCompletelyPositive)
    (e : H) (he : ‖e‖ = 1) (n : ℕ) (a : Fin n → H →L[ℂ] H) (v : Fin n → H)
    (h : (∑ i, a i (v i)) = 0) :
    0 ≤ (∑ i, ∑ j, ⟪v i, L (star (a i) * a j) (v j)⟫_ℂ).re := by
  let b (i : Fin n) := rankOne ℂ (v i) e
  have hb : (∑ i, a i * b i) = 0 := by
    ext x
    simp only [sum_apply, mul_apply_eq_comp, b, rankOne_apply, map_smul, ← Finset.smul_sum, h,
      smul_zero, zero_apply]
  have hbe (i : Fin n) : b i e = v i := by
    simp [b, inner_self_eq_norm_sq_to_K, he]
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hL n a b hb)).re_inner_nonneg_right e
  change 0 ≤ (⟪e, (∑ i, ∑ j, star (b i) * L (star (a i) * a j) * b j) e⟫_ℂ).re at hpos
  simpa only [sum_apply, inner_sum, mul_assoc, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hbe] using hpos

end ContinuousLinearMap
