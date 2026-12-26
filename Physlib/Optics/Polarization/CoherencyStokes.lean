/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Basic
public import Physlib.Optics.Polarization.CoherencyMatrix

/-!

# Equivalence Between Stokes Vectors and Coherency Matrices

Exact isomorphism of `ℝ≥0`-cones between bundled physical `Optics.StokesVector` states and
bundled positive-semidefinite `2 × 2` complex `Optics.CoherencyMatrix` states.

## i. Overview

Under the convention `C₀₁ = (S₂ - i S₃) / 2` (equivalently `S₃ = -2 * Im C₀₁`), every physical
Stokes vector `(s0, s1, s2, s3)` obeying `s0 ≥ 0` and `s1² + s2² + s3² ≤ s0²` determines a `2 × 2`
positive-semidefinite coherency matrix, and conversely every `CoherencyMatrix` extracts a valid
`StokesVector`.

The forward/backward maps use a constructive principal-minor criterion for `2 × 2` complex
Hermitian matrices via explicit `L * D * Lᴴ` factorization on the positive first-pivot regime.

## ii. Key results

- `Optics.StokesVector.toCoherencyMatrix` : Map from bundled `StokesVector` to `CoherencyMatrix`.
- `Optics.CoherencyMatrix.toStokes` : Coordinate map from `CoherencyMatrix` to `StokesVector`.
- `Optics.CoherencyMatrix.toStokes_toCoherencyMatrix` : Left inverse
  `s.toCoherencyMatrix.toStokes = s`.
- `Optics.StokesVector.toCoherencyMatrix_toStokes` : Right inverse
  `C.toStokes.toCoherencyMatrix = C`.
- `Optics.CoherencyMatrix.toStokes_add` : Additivity of coordinate extraction.
- `Optics.CoherencyMatrix.toStokes_smul` : `ℝ≥0`-equivariance of coordinate extraction.
- `Optics.CoherencyMatrix.toStokes_toCoherencyMatrix_s0` : Total Stokes intensity equals
  `v.intensity`.

- `Optics.CoherencyMatrix.stokesEquiv` : Equivalence of the two cones over nonnegative reals.
- `Optics.JonesVector.isFullyPolarized_toStokes_iff` : The only exception is zero intensity.
- `Optics.JonesVector.isOrthogonal_toStokes_iff` : Orthogonality agrees for nonzero inputs.

## iii. Table of contents

- A. Principal-minor criterion for `2 × 2` Hermitian matrices
- B. Cone maps and round-trip equivalence
- C. Jones states and polarization overlap

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 5 and 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open Matrix
open scoped ComplexOrder NNReal

namespace Optics

/-!

## A. Principal-minor criterion for `2 × 2` Hermitian matrices

-/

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

/-!

## B. Cone maps and round-trip equivalence

-/

/-- Construct the positive-semidefinite `2 × 2` complex coherency matrix associated with a physical
Stokes vector under `C₀₁ = (S₂ - i S₃) / 2`. -/
noncomputable def StokesVector.toCoherencyMatrix (s : StokesVector) : CoherencyMatrix where
  mat := !![
    (((s.s0 + s.s1) / 2 : ℝ) : ℂ), ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
    ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2, (((s.s0 - s.s1) / 2 : ℝ) : ℂ)
  ]
  posSemidef := by
    have hstar :
        star (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2) =
          ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2 := by
      apply Complex.ext <;> simp
    have hmat :
        !![(((s.s0 + s.s1) / 2 : ℝ) : ℂ), ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
          ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2, (((s.s0 - s.s1) / 2 : ℝ) : ℂ)] =
          !![(((s.s0 + s.s1) / 2 : ℝ) : ℂ), ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
            star (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2),
            (((s.s0 - s.s1) / 2 : ℝ) : ℂ)] := by
      rw [hstar]
    rw [hmat, posSemidef_fin_two_iff]
    have hs1sq : s.s1 ^ 2 ≤ s.s0 ^ 2 := by
      linarith [s.stokes_ineq, sq_nonneg s.s2, sq_nonneg s.s3]
    have hbounds := abs_le_of_sq_le_sq' hs1sq s.s0_nonneg
    refine ⟨by linarith [hbounds.1], by linarith [hbounds.2], ?_⟩
    have hnorm :
        Complex.normSq (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2) =
          (s.s2 ^ 2 + s.s3 ^ 2) / 4 := by
      have hzre : (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2).re = s.s2 / 2 := by simp
      have hzim : (((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2).im = -(s.s3 / 2) := by
        simp [neg_div]
      rw [Complex.normSq_apply, hzre, hzim]
      ring
    rw [hnorm]
    linarith [s.stokes_ineq]

/-- The diagonal entries of a coherency matrix are real. -/
lemma CoherencyMatrix.ofReal_diag_re (C : CoherencyMatrix) (i : Fin 2) :
    (((C.mat i i).re : ℝ) : ℂ) = C.mat i i := by
  rw [← Complex.conj_eq_iff_re]
  simpa [Complex.star_def] using C.posSemidef.isHermitian.apply i i

/-- Extract the physical Stokes vector from a positive-semidefinite coherency matrix under the
convention `S₃ = -2 * Im C₀₁`. -/
def CoherencyMatrix.toStokes (C : CoherencyMatrix) : StokesVector :=
  have hH : C.mat.IsHermitian := C.posSemidef.isHermitian
  have h00 := C.ofReal_diag_re 0
  have h11 := C.ofReal_diag_re 1
  have hmat :
      C.mat = !![((C.mat 0 0).re : ℂ), C.mat 0 1;
        star (C.mat 0 1), ((C.mat 1 1).re : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · rfl
    · exact (hH.apply 1 0).symm
    · exact h11.symm
  have hcrit : 0 ≤ (C.mat 0 0).re ∧ 0 ≤ (C.mat 1 1).re ∧
      Complex.normSq (C.mat 0 1) ≤ (C.mat 0 0).re * (C.mat 1 1).re :=
    (posSemidef_fin_two_iff (C.mat 0 0).re (C.mat 1 1).re (C.mat 0 1)).mp
      (hmat ▸ C.posSemidef)
  { s0 := (C.mat 0 0).re + (C.mat 1 1).re
    s1 := (C.mat 0 0).re - (C.mat 1 1).re
    s2 := 2 * (C.mat 0 1).re
    s3 := -2 * (C.mat 0 1).im
    s0_nonneg := add_nonneg hcrit.1 hcrit.2.1
    stokes_ineq := by
      have hnorm :
          Complex.normSq (C.mat 0 1) = (C.mat 0 1).re ^ 2 + (C.mat 0 1).im ^ 2 := by
        rw [Complex.normSq_apply]
        ring
      linarith [hcrit.2.2, hnorm] }

@[simp]
lemma CoherencyMatrix.toStokes_toCoherencyMatrix (s : StokesVector) :
    s.toCoherencyMatrix.toStokes = s := by
  ext <;> simp [CoherencyMatrix.toStokes, StokesVector.toCoherencyMatrix] <;> ring

@[simp]
lemma StokesVector.toCoherencyMatrix_toStokes (C : CoherencyMatrix) :
    C.toStokes.toCoherencyMatrix = C := by
  have hH : C.mat.IsHermitian := C.posSemidef.isHermitian
  have h00 := C.ofReal_diag_re 0
  have h11 := C.ofReal_diag_re 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [StokesVector.toCoherencyMatrix, CoherencyMatrix.toStokes] using h00
  · change C.toStokes.toCoherencyMatrix.mat 0 1 = C.mat 0 1
    rw [← Complex.re_add_im (C.mat 0 1)]
    apply Complex.ext <;> simp [StokesVector.toCoherencyMatrix, CoherencyMatrix.toStokes]
  · change C.toStokes.toCoherencyMatrix.mat 1 0 = C.mat 1 0
    rw [← hH.apply 1 0]
    apply Complex.ext <;> simp [StokesVector.toCoherencyMatrix, CoherencyMatrix.toStokes]
    ring
  · simpa [StokesVector.toCoherencyMatrix, CoherencyMatrix.toStokes] using h11

lemma CoherencyMatrix.toStokes_add (C D : CoherencyMatrix) :
    (C + D).toStokes = C.toStokes + D.toStokes := by
  ext
  · simp only [CoherencyMatrix.toStokes, CoherencyMatrix.mat_add, Matrix.add_apply,
      Complex.add_re, StokesVector.add_s0]; ring
  · simp only [CoherencyMatrix.toStokes, CoherencyMatrix.mat_add, Matrix.add_apply,
      Complex.add_re, StokesVector.add_s1]; ring
  · simp only [CoherencyMatrix.toStokes, CoherencyMatrix.mat_add, Matrix.add_apply,
      Complex.add_re, StokesVector.add_s2]; ring
  · simp only [CoherencyMatrix.toStokes, CoherencyMatrix.mat_add, Matrix.add_apply,
      Complex.add_im, StokesVector.add_s3]; ring

lemma CoherencyMatrix.toStokes_smul (a : ℝ≥0) (C : CoherencyMatrix) :
    (a • C).toStokes = a • C.toStokes := by
  ext <;> simp [CoherencyMatrix.toStokes] <;> ring

/-- The total Stokes intensity of a pure state matches the Jones vector intensity. -/
lemma CoherencyMatrix.toStokes_toCoherencyMatrix_s0 (v : JonesVector) :
    v.toCoherencyMatrix.toStokes.s0 = v.intensity := by
  rw [CoherencyMatrix.toStokes, JonesVector.intensity, JonesVector.norm_eq_val,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Matrix.vecMulVec_apply, Complex.mul_conj', ← Complex.ofReal_pow]

/-- The two descriptions of partially polarized light agree under incoherent addition
and nonnegative intensity scaling. -/
noncomputable def CoherencyMatrix.stokesEquiv : CoherencyMatrix ≃ₗ[ℝ≥0] StokesVector where
  toFun := CoherencyMatrix.toStokes
  invFun := StokesVector.toCoherencyMatrix
  left_inv := StokesVector.toCoherencyMatrix_toStokes
  right_inv := CoherencyMatrix.toStokes_toCoherencyMatrix
  map_add' := CoherencyMatrix.toStokes_add
  map_smul' a C := CoherencyMatrix.toStokes_smul a C

/-!

## C. Jones states and polarization overlap

-/

namespace JonesVector

/-- The Stokes state of a deterministic field, using `S₃ = -2 Im C₀₁`. -/
def toStokes (v : JonesVector) : StokesVector := v.toCoherencyMatrix.toStokes

@[simp]
lemma toStokes_s0 (v : JonesVector) : v.toStokes.s0 = v.intensity :=
  CoherencyMatrix.toStokes_toCoherencyMatrix_s0 v

/-- Scaling a Jones vector by a complex amplitude scales its Stokes vector by `‖c‖₊ ^ 2`. -/
lemma toStokes_smul (c : ℂ) (v : JonesVector) :
    (c • v).toStokes = (‖c‖₊ ^ 2) • v.toStokes := by
  rw [toStokes, toStokes, toCoherencyMatrix_smul, CoherencyMatrix.toStokes_smul]

/-- A common phase does not affect any Stokes coordinate. -/
lemma toStokes_globalPhase (v : JonesVector) (c : ℂ) (hc : ‖c‖ = 1) :
    (c • v).toStokes = v.toStokes := by
  rw [toStokes, toStokes, toCoherencyMatrix_globalPhase v c hc]

/-- Twice the squared Jones overlap is the Euclidean dot product of the four
Stokes coordinates. No normalization or nonzero input is needed. -/
lemma stokes_overlap (u v : JonesVector) :
    u.toStokes.s0 * v.toStokes.s0 + u.toStokes.s1 * v.toStokes.s1 +
      u.toStokes.s2 * v.toStokes.s2 + u.toStokes.s3 * v.toStokes.s3 =
      2 * Complex.normSq (inner ℂ u v) := by
  rw [inner_eq_val, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toStokes, CoherencyMatrix.toStokes, mat_toCoherencyMatrix, Matrix.vecMulVec_apply,
    Pi.star_apply, RCLike.inner_apply, Complex.star_def, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma toStokes_s0_pos_iff (v : JonesVector) : 0 < v.toStokes.s0 ↔ v ≠ 0 := by
  rw [toStokes_s0, intensity, sq_pos_iff, norm_ne_zero_iff]

/-- Every nonzero Jones vector gives a fully polarized beam. The zero field does not. -/
lemma isFullyPolarized_toStokes_iff (v : JonesVector) :
    v.toStokes.IsFullyPolarized ↔ v ≠ 0 := by
  refine ⟨fun h => (toStokes_s0_pos_iff v).mp h.s0_pos,
    fun hv => ⟨(toStokes_s0_pos_iff v).mpr hv, ?_⟩⟩
  have h := stokes_overlap v v
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [toStokes_s0, intensity, norm_eq_val]
  rw [toStokes_s0, intensity] at h
  simp [Complex.normSq_eq_norm_sq, norm_pow] at h
  linarith only [h]

/-- For two nonzero Jones vectors, vanishing complex overlap is equivalent to
antipodal polarization directions on the Poincaré sphere. -/
lemma isOrthogonal_toStokes_iff {u v : JonesVector} (hu : u ≠ 0) (hv : v ≠ 0) :
    u.toStokes.IsOrthogonal v.toStokes ↔ inner ℂ u v = 0 := by
  have h := stokes_overlap u v
  rw [← Complex.normSq_eq_zero]
  constructor
  · intro horth
    linarith only [h, horth.orthogonal_eq]
  · intro hz
    exact ⟨(toStokes_s0_pos_iff u).mpr hu, (toStokes_s0_pos_iff v).mpr hv,
      by linarith only [h, hz]⟩

end JonesVector

end Optics
