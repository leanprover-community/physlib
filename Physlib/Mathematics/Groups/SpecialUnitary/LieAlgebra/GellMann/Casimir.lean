/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.Fierz
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
/-!

# Quadratic Casimirs of SU(n)

The quadratic Casimirs in the defining and adjoint representations are `(n² - 1)/(2n)` and `n`.

## i. Overview

The normalization `tr (T_a T_b) = T_R δ_ab` with `T_R = 1/2` fixes both color factors.
Contracting the middle two indices of the Fierz identity gives `∑ a, T_a² = C_F I`.
The exchange term contributes `n/2` and the trace subtraction contributes `-1/(2n)`.

For the adjoint Casimir `C_A`, we evaluate the Killing form in the real Gell-Mann basis.
The convention `⁅A, B⁆ = i (A B - B A)` and the scaling `λ_a = 2 T_a` give
`ad(λ_a) λ_c = -2 ∑ b, f_acb λ_b`. Antisymmetry of the structure constants gives a minus
sign in the trace of the product of two such matrices. Comparing this trace with the
Killing form in terms of the trace pairing gives `∑ c, ∑ d, f_acd f_bcd = C_A δ_ab`.

## ii. Key results

- `SULieAlgebra.sum_gellMannGenerator_sq` evaluates the defining Casimir.
- `SULieAlgebra.sum_gellMannStructureConst_mul` evaluates the adjoint Casimir.
- `SULieAlgebra.gellMannGenerator_color_factors_three` gives the three color factors for SU(3).

## iii. Table of contents

- A. The defining representation
- B. The adjoint representation
- C. The three color factors of SU(3)

## iv. References

* H. E. Haber, *Useful relations among the generators in the defining and adjoint representations
  of SU(N)*, [equations (3)–(5)](https://arxiv.org/pdf/1912.13302#page=2),
  [equation (26)](https://arxiv.org/pdf/1912.13302#page=4) and
  [equation (45)](https://arxiv.org/pdf/1912.13302#page=7). [ref: Haber2021SU]

-/

@[expose] public section

namespace SULieAlgebra

open Matrix LieAlgebra

variable {n : ℕ}

/-!

## A. The defining representation

-/

/-- The quadratic Casimir in the defining representation is `(n² - 1) / (2n)`. -/
lemma sum_gellMannGenerator_sq [NeZero n] :
    ∑ a : GellMannIndex n, gellMannGenerator a ^ 2 =
      (((n : ℂ) ^ 2 - 1) / (2 * n)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [sq, Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [fierz, ite_true, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  split <;> field_simp

/-!

## B. The adjoint representation

-/

/-- Entries of the infinitesimal adjoint action in the real Gell-Mann basis. -/
lemma toMatrix_ad_gellMannMatrices (a b c : GellMannIndex n) :
    LinearMap.toMatrix gellMannBasis gellMannBasis (ad ℝ _ (gellMannMatrices a)) b c =
      -2 * gellMannStructureConst a c b := by
  rw [LinearMap.toMatrix_apply, gellMannBasis_apply, ad_apply, lie_gellMannMatrices]
  simp_rw [← gellMannBasis_apply]
  exact congrFun (gellMannBasis.repr_sum_self (fun i => -2 * gellMannStructureConst a c i)) b

/-- The Killing form in terms of the real, totally antisymmetric structure constants. -/
lemma killingForm_gellMannMatrices (a b : GellMannIndex n) :
    killingForm ℝ _ (gellMannMatrices a) (gellMannMatrices b) =
      -4 * ∑ c, ∑ d, gellMannStructureConst a c d * gellMannStructureConst b c d := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ gellMannBasis,
    LinearMap.toMatrix_comp gellMannBasis gellMannBasis gellMannBasis, Matrix.trace]
  simp only [diag_apply, Matrix.mul_apply, toMatrix_ad_gellMannMatrices, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← gellMannStructureConst_cycle a d c, gellMannStructureConst_swap c d a,
    gellMannStructureConst_cycle]
  ring

/-- For `SU(n)` with `n > 0` the contraction of two antisymmetric structure constants gives the
adjoint Casimir `n` times the identity on the generator indices. -/
lemma sum_gellMannStructureConst_mul [NeZero n] (a b : GellMannIndex n) :
    ∑ c, ∑ d, gellMannStructureConst a c d * gellMannStructureConst b c d =
      if a = b then (n : ℝ) else 0 := by
  have h := adjointContr_eq_killingForm (gellMannMatrices a) (gellMannMatrices b)
  rw [adjointContr_gellMannMatrices, killingForm_gellMannMatrices] at h
  split_ifs at h ⊢ <;> field_simp [NeZero.ne (n : ℝ)] at h <;> linarith

/-!

## C. The three color factors of SU(3)

-/

/-- The defining Casimir, adjoint Casimir and trace normalization of SU(3) are
`4/3`, `3` and `1/2`, respectively. -/
lemma gellMannGenerator_color_factors_three (a : GellMannIndex 3) :
    (∑ b : GellMannIndex 3, gellMannGenerator b ^ 2) = (4 / 3 : ℂ) • 1 ∧
    (∑ c, ∑ d, gellMannStructureConst a c d ^ 2) = 3 ∧
    (gellMannGenerator a ^ 2).trace = 1 / 2 := by
  rw [sum_gellMannGenerator_sq, sq (gellMannGenerator a), trace_gellMannGenerator_mul]
  simp only [sq, sum_gellMannStructureConst_mul, ite_true]
  norm_num

end SULieAlgebra
