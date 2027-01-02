/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Mathematics.ForMathlib.PosSemidef
public import Physlib.Optics.Polarization.CoherencyMatrix
public import Physlib.Optics.Polarization.Stokes
public import Physlib.Relativity.PauliMatrices.Basic

/-!

# Equivalence Between Stokes Vectors and Coherency Matrices

Exact isomorphism of `ℝ≥0`-cones between bundled physical `Optics.StokesVector` states and
bundled positive-semidefinite `2 × 2` complex `Optics.CoherencyMatrix` states.

## i. Overview

Under the convention `C₀₁ = (S₂ - i S₃) / 2` (equivalently `S₃ = -2 * Im C₀₁`), every physical
Stokes vector `(s0, s1, s2, s3)` obeying `s0 ≥ 0` and `s1² + s2² + s3² ≤ s0²` determines a `2 × 2`
positive-semidefinite coherency matrix, and conversely every `CoherencyMatrix` extracts a valid
`StokesVector`.

The forward map uses `Matrix.posSemidef_fin_two_iff` to prove positivity. In the reverse
direction, the real part of the trace gives the intensity, and the determinant gives the
Stokes inequality via `s0² - s1² - s2² - s3² = 4 Re(det C)`.

## ii. Key results

- `Optics.StokesVector.toCoherencyMatrix` : Map from bundled `StokesVector` to `CoherencyMatrix`.
- `Optics.StokesVector.intensity_toCoherencyMatrix` : Coherency intensity equals `s.s0`.
- `Optics.CoherencyMatrix.toStokes` : Coordinate map from `CoherencyMatrix` to `StokesVector`.
- `Optics.CoherencyMatrix.toStokes_toCoherencyMatrix` : Left inverse
  `s.toCoherencyMatrix.toStokes = s`.
- `Optics.StokesVector.toCoherencyMatrix_toStokes` : Right inverse
  `C.toStokes.toCoherencyMatrix = C`.
- `Optics.CoherencyMatrix.toStokes_add` : Additivity of coordinate extraction.
- `Optics.CoherencyMatrix.toStokes_smul` : `ℝ≥0`-equivariance of coordinate extraction.
- `Optics.CoherencyMatrix.stokesEquiv` : Equivalence of the two cones over nonnegative reals.
- `Optics.JonesVector.intensity_toCoherencyMatrix` : Coherency intensity equals `v.intensity`.
- `Optics.JonesVector.isFullyPolarized_toStokes_iff` : The only exception is zero intensity.
- `Optics.JonesVector.isOrthogonal_toStokes_iff` : Orthogonality agrees for nonzero inputs.
- `Optics.stokesPauli` : Pauli matrices ordered for Stokes coordinates `![σ0, σ3, σ1, σ2]`.
- `Optics.StokesVector.mat_toCoherencyMatrix_eq_sum` : Pauli expansion of coherency matrices.
- `Optics.CoherencyMatrix.toStokes_toVec` : Trace extraction of Stokes coordinates.

## iii. Table of contents

- A. Cone maps and round-trip equivalence
- B. Jones states and polarization overlap
- C. Pauli basis representation

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 5 and 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open Matrix
open scoped ComplexOrder NNReal PauliMatrix

namespace Optics

/-!

## A. Cone maps and round-trip equivalence

-/

/-- Construct the positive-semidefinite `2 × 2` complex coherency matrix associated with a physical
Stokes vector under `C₀₁ = (S₂ - i S₃) / 2`. -/
noncomputable def StokesVector.toCoherencyMatrix (s : StokesVector) : CoherencyMatrix where
  mat := !![
    (s.s0 + s.s1) / 2, (s.s2 - Complex.I * s.s3) / 2;
    (s.s2 + Complex.I * s.s3) / 2, (s.s0 - s.s1) / 2
  ]
  posSemidef := by
    convert (Matrix.posSemidef_fin_two_iff ((s.s0 + s.s1) / 2) ((s.s0 - s.s1) / 2)
      ((s.s2 - Complex.I * s.s3) / 2)).mpr ?_ using 1
    · simp
    · refine ⟨by nlinarith only [s.stokes_ineq, s.s0_nonneg],
        by nlinarith only [s.stokes_ineq, s.s0_nonneg], ?_⟩
      simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      linarith [s.stokes_ineq]

@[simp]
lemma StokesVector.intensity_toCoherencyMatrix (s : StokesVector) :
    s.toCoherencyMatrix.intensity = s.s0 := by
  simp only [CoherencyMatrix.intensity_eq, StokesVector.toCoherencyMatrix,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.div_ofNat_re, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re]
  ring

/-- Extract the physical Stokes vector from a positive-semidefinite coherency matrix under the
convention `S₃ = -2 * Im C₀₁`. -/
def CoherencyMatrix.toStokes (C : CoherencyMatrix) : StokesVector where
  s0 := (C.mat 0 0).re + (C.mat 1 1).re
  s1 := (C.mat 0 0).re - (C.mat 1 1).re
  s2 := 2 * (C.mat 0 1).re
  s3 := -2 * (C.mat 0 1).im
  s0_nonneg := C.intensity_eq ▸ C.intensity_nonneg
  stokes_ineq := by
    have hdet : 0 ≤ (C.mat.det).re :=
      (Complex.nonneg_iff.mp C.posSemidef.det_nonneg).1
    have h10 : C.mat 1 0 = star (C.mat 0 1) := (C.posSemidef.isHermitian.apply 1 0).symm
    rw [Matrix.det_fin_two, h10] at hdet
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, C.diag_im_eq_zero, mul_zero, sub_zero] at hdet
    nlinarith only [hdet]

@[simp]
lemma CoherencyMatrix.toStokes_s0 (C : CoherencyMatrix) :
    C.toStokes.s0 = C.intensity :=
  C.intensity_eq.symm

@[simp]
lemma CoherencyMatrix.toStokes_toCoherencyMatrix (s : StokesVector) :
    s.toCoherencyMatrix.toStokes = s := by
  ext <;> simp [CoherencyMatrix.toStokes, StokesVector.toCoherencyMatrix] <;> ring

@[simp]
lemma StokesVector.toCoherencyMatrix_toStokes (C : CoherencyMatrix) :
    C.toStokes.toCoherencyMatrix = C := by
  have h10 : C.mat 1 0 = star (C.mat 0 1) := (C.posSemidef.isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [StokesVector.toCoherencyMatrix, CoherencyMatrix.toStokes, h10,
      C.diag_im_eq_zero, neg_div]

@[simp]
lemma CoherencyMatrix.toStokes_zero : (0 : CoherencyMatrix).toStokes = 0 := by
  ext <;> simp [CoherencyMatrix.toStokes]

@[simp]
lemma CoherencyMatrix.toStokes_add (C D : CoherencyMatrix) :
    (C + D).toStokes = C.toStokes + D.toStokes := by
  ext <;> simp [CoherencyMatrix.toStokes] <;> ring

@[simp]
lemma CoherencyMatrix.toStokes_smul (a : ℝ≥0) (C : CoherencyMatrix) :
    (a • C).toStokes = a • C.toStokes := by
  ext <;> simp [CoherencyMatrix.toStokes] <;> ring

/-- The two descriptions of partially polarized light agree under incoherent addition
and nonnegative intensity scaling. -/
noncomputable def CoherencyMatrix.stokesEquiv : CoherencyMatrix ≃ₗ[ℝ≥0] StokesVector where
  toFun := CoherencyMatrix.toStokes
  invFun := StokesVector.toCoherencyMatrix
  left_inv := StokesVector.toCoherencyMatrix_toStokes
  right_inv := CoherencyMatrix.toStokes_toCoherencyMatrix
  map_add' := CoherencyMatrix.toStokes_add
  map_smul' a C := CoherencyMatrix.toStokes_smul a C

@[simp]
lemma CoherencyMatrix.stokesEquiv_apply (C : CoherencyMatrix) :
    CoherencyMatrix.stokesEquiv C = C.toStokes := rfl

@[simp]
lemma CoherencyMatrix.stokesEquiv_symm_apply (s : StokesVector) :
    CoherencyMatrix.stokesEquiv.symm s = s.toCoherencyMatrix := rfl

/-!

## B. Jones states and polarization overlap

-/

namespace JonesVector

/-- The coherency matrix of a Jones vector preserves its intensity. -/
@[simp]
lemma intensity_toCoherencyMatrix (v : JonesVector) :
    v.toCoherencyMatrix.intensity = v.intensity := by
  rw [CoherencyMatrix.intensity_eq, JonesVector.intensity, JonesVector.norm_eq_val,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Matrix.vecMulVec_apply, Complex.mul_conj', ← Complex.ofReal_pow]

/-- The Stokes state of a deterministic field, using `S₃ = -2 Im C₀₁`. -/
def toStokes (v : JonesVector) : StokesVector := v.toCoherencyMatrix.toStokes

@[simp]
lemma toStokes_s0 (v : JonesVector) : v.toStokes.s0 = v.intensity := by
  simp [toStokes]

/-- Scaling a Jones vector by a complex amplitude scales its Stokes vector by `‖c‖₊ ^ 2`. -/
lemma toStokes_smul (c : ℂ) (v : JonesVector) :
    (c • v).toStokes = (‖c‖₊ ^ 2) • v.toStokes := by
  simp [toStokes, toCoherencyMatrix_smul]

/-- A common phase does not affect any Stokes coordinate. -/
lemma toStokes_globalPhase (v : JonesVector) (c : ℂ) (hc : ‖c‖ = 1) :
    (c • v).toStokes = v.toStokes := by
  simp [toStokes, toCoherencyMatrix_globalPhase v c hc]

/-- Twice the squared Jones overlap is the Euclidean dot product of the four
Stokes coordinates. No normalization or nonzero input is needed. -/
lemma stokes_overlap (u v : JonesVector) :
    u.toStokes.s0 * v.toStokes.s0 + u.toStokes.s1 * v.toStokes.s1 +
      u.toStokes.s2 * v.toStokes.s2 + u.toStokes.s3 * v.toStokes.s3 =
      2 * ‖inner ℂ u v‖ ^ 2 := by
  rw [Complex.sq_norm, inner_eq_val, PiLp.inner_apply, Fin.sum_univ_two]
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
  simp_all [intensity, norm_pow]
  linarith only [h]

/-- For two nonzero Jones vectors, vanishing complex overlap is equivalent to
antipodal polarization directions on the Poincaré sphere. -/
lemma isOrthogonal_toStokes_iff {u v : JonesVector} (hu : u ≠ 0) (hv : v ≠ 0) :
    u.toStokes.IsOrthogonal v.toStokes ↔ inner ℂ u v = 0 := by
  have h := stokes_overlap u v
  rw [← norm_eq_zero, ← sq_eq_zero_iff]
  constructor
  · intro horth
    linarith only [h, horth.orthogonal_eq]
  · intro hz
    exact ⟨(toStokes_s0_pos_iff u).mpr hu, (toStokes_s0_pos_iff v).mpr hv,
      by linarith only [h, hz]⟩

end JonesVector

/-!

## C. Pauli basis representation

-/

/-- The Pauli matrices ordered to match Stokes coordinates `(S₀, S₁, S₂, S₃)`:
`![σ0, σ3, σ1, σ2]`. -/
noncomputable def stokesPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![σ0, σ3, σ1, σ2]

/-- Every matrix in the Stokes-ordered Pauli basis is Hermitian. -/
lemma stokesPauli_conjTranspose (i : Fin 4) : (stokesPauli i)ᴴ = stokesPauli i := by
  fin_cases i <;> dsimp [stokesPauli] <;> exact PauliMatrix.pauliMatrix_selfAdjoint _

/-- The Stokes-ordered Pauli basis is orthogonal under the Hilbert–Schmidt trace pairing. -/
@[simp]
lemma trace_stokesPauli_mul (i j : Fin 4) :
    Matrix.trace (stokesPauli i * stokesPauli j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [stokesPauli, PauliMatrix.pauliMatrix] <;> norm_num

/-- Expand a coherency matrix in the Stokes-ordered Pauli basis. -/
lemma StokesVector.mat_toCoherencyMatrix_eq_sum (s : StokesVector) :
    s.toCoherencyMatrix.mat =
      (1 / 2 : ℂ) • ∑ j : Fin 4, (s.toVec j : ℂ) • stokesPauli j := by
  rw [Fin.sum_univ_four]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [StokesVector.toCoherencyMatrix, stokesPauli, PauliMatrix.pauliMatrix] <;>
    ring

/-- Each Stokes coordinate of a coherency matrix is the real trace against the matching
Pauli matrix. -/
lemma CoherencyMatrix.toStokes_toVec (C : CoherencyMatrix) (i : Fin 4) :
    C.toStokes.toVec i = (Matrix.trace (stokesPauli i * C.mat)).re := by
  have h10 : C.mat 1 0 = star (C.mat 0 1) := (C.posSemidef.isHermitian.apply 1 0).symm
  fin_cases i <;>
    simp [CoherencyMatrix.toStokes, stokesPauli, PauliMatrix.pauliMatrix,
      Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10] <;>
    ring

end Optics
