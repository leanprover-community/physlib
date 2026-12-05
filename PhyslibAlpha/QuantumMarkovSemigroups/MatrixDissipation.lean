/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.QuantumMarkovSemigroups.Generator

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Dissipation at all matrix levels

The dissipative kernel of a conditionally completely positive map stays positive at every matrix
level.

## i. Overview

Positivity of C⋆-algebra-valued matrices can be tested using columns over the same algebra.
This lets the positivity of a dissipative kernel control all matrix amplifications.

## ii. Key results

* `CStarMatrix.nonneg_of_sum_star_mul_mul_nonneg` is the column test for positivity.
* `ContinuousLinearMap.IsConditionallyCompletelyPositive.amplification_dissipative` gives
  the dissipation inequality in every matrix algebra.

## iii. Table of contents

- A. Column tests for positivity
- B. Matrix amplifications of the dissipation inequality

## iv. References

* None.

-/

@[expose] public section

open scoped CStarAlgebra NNReal

namespace CStarMatrix

/-! ## A. Column tests for positivity -/

variable {A n : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Fintype n] [DecidableEq n]

private local instance :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix n n A) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

private local instance : NonnegSpectrumClass ℝ (CStarMatrix n n A) :=
  CStarAlgebra.instNonnegSpectrumClass'

/-- A positive matrix over a C⋆-algebra factors as a Gram matrix. -/
lemma exists_eq_star_mul_self_of_nonneg {M : CStarMatrix n n A} (hM : 0 ≤ M) :
    ∃ Q : CStarMatrix n n A, M = star Q * Q :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM

private lemma eq_zero_of_nonneg_of_diagonal_eq_zero {M : CStarMatrix n n A} (hM : 0 ≤ M)
    (hdiag : ∀ i, M i i = 0) : M = 0 := by
  classical
  obtain ⟨Q, rfl⟩ := exists_eq_star_mul_self_of_nonneg hM
  have hQ (i j : n) : Q i j = 0 := by
    have hj : (∑ k, star (Q k j) * Q k j) = 0 := by
      simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply] using hdiag j
    exact star_mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg (Q k j))).mp hj i
        (Finset.mem_univ _))
  have : Q = 0 := CStarMatrix.ext fun i j => hQ i j
  simp [this]

/-- A self-adjoint C⋆-algebra-valued matrix is positive if every column has a
nonnegative quadratic value. -/
lemma nonneg_of_sum_star_mul_mul_nonneg {M : CStarMatrix n n A}
    (hM : IsSelfAdjoint M)
    (h : ∀ b : n → A, 0 ≤ ∑ i, ∑ j, star (b i) * M i j * b j) : 0 ≤ M := by
  classical
  let Q := M⁻
  have hQ : 0 ≤ Q := CFC.negPart_nonneg M
  have hQM : star Q * M * Q = -(Q ^ 3) := by
    have hsplit : M = M⁺ - Q := (CFC.posPart_sub_negPart M hM).symm
    rw [hQ.isSelfAdjoint.star_eq, hsplit, mul_sub]
    simp [Q, pow_succ]
  have hdiag (j : n) : 0 ≤ (star Q * M * Q) j j := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact h (fun i => Q i j)
  have hcubepos : 0 ≤ Q ^ 3 := by
    simpa [hQ.isSelfAdjoint.star_eq, pow_succ] using star_left_conjugate_nonneg hQ Q
  have hcube : Q ^ 3 = 0 := by
    refine eq_zero_of_nonneg_of_diagonal_eq_zero hcubepos fun j => ?_
    have hj := hdiag j
    rw [hQM] at hj
    change 0 ≤ -((Q ^ 3) j j) at hj
    rw [neg_nonneg] at hj
    exact le_antisymm hj (CStarMatrix.nonneg_apply_self hcubepos j)
  have h4 : Q ^ (2 ^ 2) = 0 := by
    change Q ^ 4 = 0
    rw [pow_succ, hcube, zero_mul]
  have hnorm := hQ.isSelfAdjoint.norm_pow_two_pow 2
  rw [h4, norm_zero] at hnorm
  exact (CFC.negPart_eq_zero_iff M hM).mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm.symm))

/-! ## B. Matrix amplifications of the dissipation inequality -/

/-- Entrywise application of a bounded map as a bounded map between matrix algebras. -/
noncomputable def amplification {B : Type*} [NonUnitalCStarAlgebra B]
    (L : A →L[ℂ] B) : CStarMatrix n n A →L[ℂ] CStarMatrix n n B where
  toLinearMap := CStarMatrix.mapₗ L.toLinearMap
  cont := by
    change Continuous (fun X : CStarMatrix n n A =>
      CStarMatrix.ofMatrix (fun i j : n => L (X i j)))
    apply CStarMatrix.ofMatrixL.continuous.comp
    exact continuous_pi fun i => continuous_pi fun j =>
      L.continuous.comp ((continuous_apply j).comp (continuous_apply i))

omit [PartialOrder A] [StarOrderedRing A] [Fintype n] [DecidableEq n] in
@[simp]
lemma amplification_apply {B : Type*} [NonUnitalCStarAlgebra B]
    (L : A →L[ℂ] B) (X : CStarMatrix n n A) (i j : n) :
    amplification L X i j = L (X i j) :=
  rfl

/-- The amplification of endomorphisms is a ring homomorphism for composition. -/
noncomputable def amplificationRingHom : (A →L[ℂ] A) →+*
    (CStarMatrix n n A →L[ℂ] CStarMatrix n n A) where
  toFun := amplification
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Amplification is continuous in the operator norm. -/
lemma continuous_amplificationRingHom :
    Continuous (amplificationRingHom (A := A) (n := n)) := by
  let E : (n → n → A) ≃L[ℂ] CStarMatrix n n A := ofMatrixL
  let F : (A →L[ℂ] A) →ₗ[ℂ] (CStarMatrix n n A →L[ℂ] CStarMatrix n n A) :=
    { amplificationRingHom.toAddMonoidHom with
      map_smul' r L := by
        ext
        simp [amplificationRingHom] }
  have hbound (L : A →L[ℂ] A) : ‖F L‖ ≤ ‖E.toContinuousLinearMap‖ * ‖L‖ := by
    refine (F L).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun X => ?_
    have hmat : ‖E.symm (amplification L X)‖ ≤ ‖L‖ * ‖X‖ := by
      have hnon := mul_nonneg (norm_nonneg L) (norm_nonneg X)
      rw [pi_norm_le_iff_of_nonneg hnon]
      intro i
      rw [pi_norm_le_iff_of_nonneg hnon]
      intro j
      change ‖L (X i j)‖ ≤ _
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left norm_entry_le_norm (norm_nonneg _))
    calc
      ‖F L X‖ = ‖E (E.symm (amplification L X))‖ := by
        rw [E.apply_symm_apply]
        rfl
      _ ≤ ‖E.toContinuousLinearMap‖ * (‖L‖ * ‖X‖) :=
        (E.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hmat (norm_nonneg _))
      _ = _ := (mul_assoc _ _ _).symm
  exact (F.mkContinuous _ hbound).continuous

/-- Entrywise amplification commutes with the bounded operator exponential. -/
lemma amplification_exp (L : A →L[ℂ] A) :
    amplification (NormedSpace.exp L) = NormedSpace.exp (amplification (n := n) L) := by
  let +nondep : NormedAlgebra ℚ (A →L[ℂ] A) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (CStarMatrix n n A →L[ℂ] CStarMatrix n n A) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp amplificationRingHom continuous_amplificationRingHom L

end CStarMatrix

namespace ContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every matrix amplification of a conditionally completely positive,
unit-annihilating and adjoint-preserving map satisfies the dissipation inequality. -/
lemma IsConditionallyCompletelyPositive.amplification_dissipative {L : A →L[ℂ] A}
    (hL : L.IsConditionallyCompletelyPositive) (hone : L 1 = 0)
    (hstar : ∀ a, L (star a) = star (L a)) {m : ℕ} (X : CStarMatrix (Fin m) (Fin m) A) :
    0 ≤ (CStarMatrix.amplification L).dissipationKernel X X := by
  let G := (CStarMatrix.amplification L).dissipationKernel X X
  have hentry (i j : Fin m) : G i j = ∑ k, L.dissipationKernel (X k i) (X k j) := by
    simp [G, dissipationKernel, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      map_sum, Finset.sum_sub_distrib]
  apply CStarMatrix.nonneg_of_sum_star_mul_mul_nonneg (M := G)
  · apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.star_apply, hentry, hentry, star_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [dissipationKernel, star_sub, star_mul, ← hstar, star_star]
    abel
  · intro b
    simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
    calc
      0 ≤ ∑ k, ∑ i, ∑ j, star (b i) * L.dissipationKernel (X k i) (X k j) * b j :=
        Finset.sum_nonneg fun k _ => hL.sum_dissipationKernel_nonneg hone hstar m (X k) b
      _ = ∑ i, ∑ j, ∑ k, star (b i) * L.dissipationKernel (X k i) (X k j) * b j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end ContinuousLinearMap
