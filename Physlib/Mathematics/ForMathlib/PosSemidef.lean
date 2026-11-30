/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.Hermitian

/-!
# A determinant bound for positive semidefinite matrices

If `-A ≤ B ≤ A` in the Loewner order, then `‖det B‖ ≤ det A`.

## i. Overview

The order `A ≤ B` means that `B - A` is positive semidefinite. The inequalities
`-A ≤ B ≤ A` imply that `A` is positive semidefinite and `B` is Hermitian.
For positive definite `A` conjugation by its inverse square root reduces the determinant bound
to the case `A = 1`. Adding `ε` to the diagonal gives the bound for positive semidefinite `A`.

## ii. Key results

- `Matrix.norm_det_le_one` : `‖det K‖ ≤ 1` when `-1 ≤ K ≤ 1`.
- `Matrix.norm_det_le_re_det` : `‖det B‖ ≤ det A` when `-A ≤ B ≤ A`.
- `Matrix.abs_det_le_det_of_posSemidef` : `|det W| ≤ det S` when `S + i W` is positive
  semidefinite.

## iii. Table of contents

- A. Matrices between `-1` and `1`
- B. Positive definite matrices
- C. Positive semidefinite matrices
- D. Real and imaginary parts

## iv. References

* None.

-/

@[expose] public section

namespace Matrix

open scoped ComplexOrder MatrixOrder
open Filter Topology

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ## A. Matrices between `-1` and `1` -/

/-- A matrix `K` with `-1 ≤ K ≤ 1` has `‖det K‖ ≤ 1`. -/
lemma norm_det_le_one {K : Matrix n n 𝕜} (h₁ : -1 ≤ K) (h₂ : K ≤ 1) : ‖K.det‖ ≤ 1 := by
  have hK : K.IsHermitian := by simpa using isHermitian_one.sub (le_iff.mp h₂).1
  rw [hK.det_eq_prod_eigenvalues, norm_prod]
  refine Finset.prod_le_one₀ (by simp) ?_
  intro i _
  rw [RCLike.norm_ofReal]
  exact hK.abs_eigenvalues_le_one h₁ h₂ i

/-! ## B. Positive definite matrices -/

namespace PosDef

/-- The inverse square root `T` of a positive definite `A` satisfies `T A Tᴴ = 1`. -/
lemma inv_sqrt_mul_mul_conjTranspose {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * ((CFC.sqrt A)⁻¹)ᴴ = 1 := by
  have hs : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hu := (isUnit_iff_isUnit_det _).mp
    (IsStrictlyPositive.isUnit_cfcSqrt A hA.isStrictlyPositive)
  rw [conjTranspose_nonsing_inv, hs]
  nth_rw 2 [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [← mul_assoc, nonsing_inv_mul _ hu, one_mul, mul_nonsing_inv _ hu]

/-- If `-A ≤ B ≤ A` for a positive definite `A`, then `‖det B‖ ≤ re (det A)`: conjugating by the
inverse square root of `A` puts `B` between `-1` and `1`. -/
lemma norm_det_le_re_det {A B : Matrix n n 𝕜} (hA : A.PosDef) (h₁ : -A ≤ B) (h₂ : B ≤ A) :
    ‖B.det‖ ≤ RCLike.re A.det := by
  set T := (CFC.sqrt A)⁻¹
  have hT : T * A * Tᴴ = 1 := hA.inv_sqrt_mul_mul_conjTranspose
  have hm : T * B * Tᴴ ≤ 1 := by
    simpa only [star_eq_conjTranspose, hT] using star_right_conjugate_le_conjugate h₂ T
  have hp : -1 ≤ T * B * Tᴴ := by
    simpa only [star_eq_conjTranspose, mul_neg, neg_mul, hT] using
      star_right_conjugate_le_conjugate h₁ T
  have hBK : B.det = (T * B * Tᴴ).det * A.det := calc
    B.det = B.det * (T * A * Tᴴ).det := by rw [hT, det_one, mul_one]
    _ = _ := by simp only [det_mul]; ring
  have hdet : RCLike.re A.det = ‖A.det‖ := by
    simpa only [RCLike.ofReal_re] using
      (congrArg RCLike.re (RCLike.norm_of_nonneg' hA.det_pos.le)).symm
  rw [hBK, norm_mul, hdet]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_det_le_one hp hm)

end PosDef

/-! ## C. Positive semidefinite matrices -/

/-- If `-A ≤ B ≤ A`, then `‖det B‖ ≤ re (det A)`. Adding `ε` makes `A` positive definite and the
bound follows as `ε → 0`. -/
lemma norm_det_le_re_det {A B : Matrix n n 𝕜} (h₁ : -A ≤ B) (h₂ : B ≤ A) :
    ‖B.det‖ ≤ RCLike.re A.det := by
  have hA : A.PosSemidef := by
    have h := le_iff.mp (h₁.trans h₂)
    rw [sub_neg_eq_add] at h
    simpa [← two_smul ℝ A, smul_smul] using h.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have key (ε : ℝ) (hε : 0 < ε) : ‖B.det‖ ≤ RCLike.re (A + (ε : 𝕜) • 1).det := by
    have hε1 : 0 ≤ (ε : 𝕜) • (1 : Matrix n n 𝕜) :=
      (PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hε.le)).nonneg
    exact (PosDef.posSemidef_add hA (PosDef.one.smul (RCLike.ofReal_pos.mpr hε))).norm_det_le_re_det
      ((neg_le_neg (le_add_of_nonneg_right hε1)).trans h₁) (h₂.trans (le_add_of_nonneg_right hε1))
  have hc : Continuous fun ε : ℝ ↦ RCLike.re (A + (ε : 𝕜) • 1).det := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [RCLike.ofReal_zero, zero_smul, add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-! ## D. Real and imaginary parts -/

/-- For real `S` and `W`, if `S + i W` is positive semidefinite then `|det W| ≤ det S`. -/
lemma abs_det_le_det_of_posSemidef {S W : Matrix n n ℝ}
    (h : (S.map Complex.ofReal + Complex.I • W.map Complex.ofReal).PosSemidef) :
    |W.det| ≤ S.det := by
  have h₁ : -S.map Complex.ofReal ≤ Complex.I • W.map Complex.ofReal := by
    rw [le_iff, sub_neg_eq_add, add_comm]
    exact h
  have h₂ : Complex.I • W.map Complex.ofReal ≤ S.map Complex.ofReal := by
    rw [le_iff]
    convert h.transpose using 1
    rw [← h.1.eq, conjTranspose_transpose]
    ext i j
    simp [sub_eq_add_neg]
  have hd := norm_det_le_re_det h₁ h₂
  rwa [det_smul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    show (W.map Complex.ofReal).det = W.det from (RingHom.map_det Complex.ofRealHom W).symm,
    show (S.map Complex.ofReal).det = S.det from (RingHom.map_det Complex.ofRealHom S).symm,
    Complex.norm_real, Real.norm_eq_abs, RCLike.re_to_complex, Complex.ofReal_re] at hd

end Matrix
