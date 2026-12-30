/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Tong Liu
-/
module

public import Physlib.Mathematics.ForMathlib.Hermitian

/-!
# A determinant bound for positive semidefinite matrices

If `-A ≤ B ≤ A`, then `‖det B‖ ≤ det A`.

## i. Overview

The order `A ≤ B` means that `B - A` is positive semidefinite. The inequalities
`-A ≤ B ≤ A` imply that `A` is positive semidefinite and `B` is Hermitian.
For positive definite `A` conjugation by its inverse square root reduces the determinant bound
to the case `A = 1`.

## ii. Key results

- `Matrix.norm_det_le_one` : `‖det K‖ ≤ 1` when `-1 ≤ K ≤ 1`.
- `Matrix.norm_det_le_re_det` : `‖det B‖ ≤ det A` when `-A ≤ B ≤ A`.
- `Matrix.abs_det_le_det_of_posSemidef` : `|det W| ≤ det S` when `S + i W` is positive
  semidefinite.
- `Matrix.posSemidef_fin_two_iff` : principal-minor criterion for `2 × 2` complex Hermitian
  matrices.

## iii. Table of contents

- A. Matrices between `-1` and `1`
- B. Positive definite matrices
- C. Positive semidefinite matrices
- D. Real and imaginary parts
- E. Two-by-two complex Hermitian matrices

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

/-- If `-A ≤ B ≤ A`, then `‖det B‖ ≤ re (det A)`. -/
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

/-! ## E. Two-by-two complex Hermitian matrices -/

private lemma posSemidef_of_positive_pivot (a d : ℝ) (z : ℂ) (haPos : 0 < a)
    (hz : Complex.normSq z ≤ a * d) :
    (!![(a : ℂ), z; star z, (d : ℂ)]).PosSemidef := by
  have ha := haPos.le
  have ha0 := haPos.ne'
  let r : ℝ := d - Complex.normSq z / a
  have hr : 0 ≤ r := by
    dsimp [r]
    rw [sub_nonneg, div_le_iff₀ haPos]
    simpa [mul_comm] using hz
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (r : ℂ)]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; star z / (a : ℂ), 1]
  have hD : D.PosSemidef := by
    dsimp [D]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [ha, hr]
  have hfactor : L * D * Lᴴ = !![(a : ℂ), z; star z, (d : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [L, D, Matrix.mul_apply, Matrix.vecMul_eq_sum, Matrix.diagonal_apply,
        Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self, r]
    all_goals field_simp [ha0]
    ring
  rw [← hfactor]
  exact hD.mul_mul_conjTranspose_same L

/-- The two diagonal entries and the determinant characterize positivity in dimension two. -/
lemma posSemidef_fin_two_iff (a d : ℝ) (z : ℂ) :
    (!![(a : ℂ), z; star z, (d : ℂ)]).PosSemidef ↔
      0 ≤ a ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d := by
  constructor
  · intro hM
    have haC : (0 : ℂ) ≤ (a : ℂ) := by
      simpa using hM.diag_nonneg (i := (0 : Fin 2))
    have hdC : (0 : ℂ) ≤ (d : ℂ) := by
      simpa using hM.diag_nonneg (i := (1 : Fin 2))
    have ha : 0 ≤ a := by simpa using haC
    have hd : 0 ≤ d := by simpa using hdC
    have hdetC : (0 : ℂ) ≤ ((a * d - Complex.normSq z : ℝ) : ℂ) := by
      simpa [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj] using hM.det_nonneg
    have hdet : 0 ≤ a * d - Complex.normSq z := by
      simpa using (RCLike.nonneg_iff.mp hdetC).1
    exact ⟨ha, hd, by linarith⟩
  · rintro ⟨ha, hd, hz⟩
    by_cases ha0 : a = 0
    · have hnormSq : Complex.normSq z = 0 := by
        apply le_antisymm
        · simpa [ha0] using hz
        · exact Complex.normSq_nonneg z
      have hz0 : z = 0 := Complex.normSq_eq_zero.mp hnormSq
      subst a
      subst z
      have hdiag : (Matrix.diagonal ![(0 : ℂ), (d : ℂ)]).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        fin_cases i <;> simp [hd]
      have hmatrix :
          Matrix.diagonal ![(0 : ℂ), (d : ℂ)] = !![(0 : ℂ), 0; 0, (d : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      have htarget := hmatrix ▸ hdiag
      simpa using htarget
    · exact posSemidef_of_positive_pivot a d z (lt_of_le_of_ne ha (Ne.symm ha0)) hz

end Matrix
