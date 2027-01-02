/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Mueller
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

/-!

# Cloude–Choi Coherency Matrix for Jones–Mueller Ensembles

Cloude–Choi positive-semidefinite `4 × 4` Hermitian witness matrices associated with
deterministic `Optics.JonesMatrix` elements and finite nonnegative-weighted Jones ensembles.

## i. Overview

A cone-preserving `Optics.MuellerMatrix` guarantees physical output for each individual Stokes
vector, but physical realizability as an incoherent ensemble of deterministic Jones systems
requires positive semidefiniteness of the associated `4 × 4` Hermitian Cloude–Choi coherency
matrix `H`.

Using row-major vectorization `vec J = ![J₀₀, J₀₁, J₁₀, J₁₁]`, each deterministic Jones matrix
defines a rank-one positive-semidefinite matrix `J.choiMatrix = (1 / 2) • (v vᴴ)`. This matrix is
invariant under unit-modulus global phase and satisfies
`Re(Tr(J.choiMatrix)) = J.toMueller.mat 0 0`.
Finite nonnegative-weighted ensembles preserve both positive semidefiniteness and the exact trace
identity.

## ii. Key results

- `Optics.JonesMatrix.vec` : Row-major vectorization `Fin 4 → ℂ` of a `2 × 2` Jones matrix.
- `Optics.JonesMatrix.choiMatrix` : Scaled rank-one Cloude–Choi matrix `(1 / 2) • (v vᴴ)`.
- `Optics.JonesMatrix.choiMatrix_posSemidef` : Positive semidefiniteness of `J.choiMatrix`.
- `Optics.JonesMatrix.choiMatrix_globalPhase` : Global phase invariance (`‖c‖ = 1`).
- `Optics.JonesMatrix.trace_choiMatrix_re` : Exact intensity identity `Re(Tr H) = M₀₀`.
- `Optics.weightedMueller` : Finite nonnegative-weighted incoherent Mueller ensemble.
- `Optics.weightedChoi` : Corresponding weighted Cloude–Choi coherency matrix.
- `Optics.JonesMatrix.ofVec` : Inverse map reconstructing a `JonesMatrix` from `Fin 4 → ℂ`.
- `Optics.weightedChoi_posSemidef` : Every finite nonnegative-weighted ensemble has `H ⪰ 0`.
- `Optics.posSemidef_exists_weightedChoi` : Spectral decomposition converse (`H ⪰ 0 →` ensemble).
- `Optics.posSemidef_iff_exists_weightedChoi` : Exact Cloude–Choi realizability equivalence.
- `Optics.trace_weightedChoi_re` : Ensemble intensity identity `Re(Tr H) = M₀₀`.

## iii. Table of contents

- A. Deterministic Jones Cloude–Choi matrix
- B. Finite nonnegative-weighted Jones–Mueller ensembles

## iv. References

- D. H. Goldstein, *Polarized Light*, 3rd ed. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder NNReal PauliMatrix

namespace Optics

/-!

## A. Deterministic Jones Cloude–Choi matrix

-/

namespace JonesMatrix

/-- Row-major vectorization `![J₀₀, J₀₁, J₁₀, J₁₁]` of a `2 × 2` complex Jones matrix. -/
def vec (J : JonesMatrix) : Fin 4 → ℂ :=
  ![J.mat 0 0, J.mat 0 1, J.mat 1 0, J.mat 1 1]

/-- Reconstruct a `2 × 2` complex Jones matrix from its row-major vectorization. -/
def ofVec (v : Fin 4 → ℂ) : JonesMatrix :=
  ⟨!![v 0, v 1; v 2, v 3]⟩

@[simp]
lemma vec_ofVec (v : Fin 4 → ℂ) : (ofVec v).vec = v := by
  funext i
  fin_cases i <;> rfl

@[simp]
lemma ofVec_vec (J : JonesMatrix) : ofVec J.vec = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Column-matrix form of `JonesMatrix.vec`. -/
def vecCol (J : JonesMatrix) : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.of fun i _ => J.vec i

/-- The scaled rank-one Cloude–Choi coherency matrix `(1 / 2) • (v vᴴ)` associated with a
deterministic `JonesMatrix`. -/
noncomputable def choiMatrix (J : JonesMatrix) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • (J.vecCol * J.vecColᴴ)

/-- The Cloude–Choi matrix of any deterministic Jones matrix is positive semidefinite. -/
lemma choiMatrix_posSemidef (J : JonesMatrix) : J.choiMatrix.PosSemidef := by
  rw [choiMatrix]
  exact (Matrix.posSemidef_self_mul_conjTranspose J.vecCol).smul (by positivity)

/-- Unit-modulus global phase leaves the Cloude–Choi matrix unchanged. -/
lemma choiMatrix_globalPhase (c : ℂ) (hc : ‖c‖ = 1) (J : JonesMatrix) :
    (c • J).choiMatrix = J.choiMatrix := by
  have hc' : c * star c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.conj_mul', hc]
    norm_num
  have hcol : (c • J).vecCol = c • J.vecCol := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecCol, vec]
  rw [choiMatrix, choiMatrix, hcol, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hc', one_smul]

/-- The real part of the trace of the Cloude–Choi matrix equals the `M₀₀` entry of the
induced Mueller matrix. -/
lemma trace_choiMatrix_re (J : JonesMatrix) :
    (J.choiMatrix.trace).re = J.toMueller.mat 0 0 := by
  have hσ0 : stokesPauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stokesPauli, PauliMatrix.pauliMatrix]
  rw [choiMatrix, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (1 / 2 : ℝ) * (J.vecCol * J.vecColᴴ).trace.re =
    (Matrix.trace (stokesPauli 0 * (J.mat * stokesPauli 0 * J.matᴴ))).re / 2
  rw [hσ0, Matrix.one_mul, Matrix.mul_one]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, vecCol, vec]
  ring

end JonesMatrix

/-!

## B. Finite nonnegative-weighted Jones–Mueller ensembles

-/

/-- Incoherent superposition of a finite nonnegative-weighted ensemble of deterministic
Jones–Mueller matrices. -/
noncomputable def weightedMueller {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (K : ι → JonesMatrix) : MuellerMatrix :=
  ∑ i, w i • (K i).toMueller

@[simp]
lemma mat_weightedMueller {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (K : ι → JonesMatrix) :
    (weightedMueller w K).mat = ∑ i, (w i : ℝ) • (K i).toMueller.mat := by
  rw [weightedMueller]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Weighted Cloude–Choi coherency matrix of a finite nonnegative-weighted Jones ensemble. -/
noncomputable def weightedChoi {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (K : ι → JonesMatrix) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i, (w i : ℝ) • (K i).choiMatrix

/-- Every finite nonnegative-weighted Jones ensemble has a positive-semidefinite
Cloude–Choi coherency matrix. -/
lemma weightedChoi_posSemidef {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (K : ι → JonesMatrix) :
    (weightedChoi w K).PosSemidef := by
  rw [weightedChoi]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    (K i).choiMatrix_posSemidef.smul (NNReal.coe_nonneg (w i))

/-- Converse Cloude–Choi spectral decomposition: every `4 × 4` complex positive-semidefinite
matrix admits an exact finite nonnegative-weighted Jones ensemble representation with at most
4 deterministic modes. -/
lemma posSemidef_exists_weightedChoi (H : Matrix (Fin 4) (Fin 4) ℂ) (hH : H.PosSemidef) :
    ∃ (w : Fin 4 → ℝ≥0) (K : Fin 4 → JonesMatrix), weightedChoi w K = H := by
  let hHerm : H.IsHermitian := hH.isHermitian
  let U : Matrix (Fin 4) (Fin 4) ℂ := hHerm.eigenvectorUnitary
  let eig : Fin 4 → ℝ := hHerm.eigenvalues
  let w : Fin 4 → ℝ≥0 := fun k => ⟨2 * eig k, by linarith [hH.eigenvalues_nonneg k]⟩
  let K : Fin 4 → JonesMatrix := fun k => JonesMatrix.ofVec (fun a => U a k)
  refine ⟨w, K, ?_⟩
  ext a b
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ eig) * star U := hHerm.spectral_theorem
  have hEntry : H a b = ∑ k : Fin 4, U a k * (eig k : ℂ) * star (U b k) := by
    rw [hspec]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_assoc]
  rw [hEntry]
  simp only [weightedChoi, JonesMatrix.choiMatrix, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
    JonesMatrix.vecCol, Matrix.of_apply, K, JonesMatrix.vec_ofVec,
    Complex.real_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : (w k : ℝ) = 2 * eig k := rfl
  rw [hw]
  push_cast
  ring

/-- Exact Cloude–Choi characterization: a `4 × 4` complex matrix is positive semidefinite if and
only if it is the Cloude–Choi coherency matrix of a finite nonnegative-weighted
Jones ensemble. -/
lemma posSemidef_iff_exists_weightedChoi (H : Matrix (Fin 4) (Fin 4) ℂ) :
    H.PosSemidef ↔ ∃ (w : Fin 4 → ℝ≥0) (K : Fin 4 → JonesMatrix), weightedChoi w K = H :=
  ⟨posSemidef_exists_weightedChoi H, fun ⟨w, K, h⟩ => h ▸ weightedChoi_posSemidef w K⟩

/-- Exact ensemble intensity identity:
`Re(Tr(weightedChoi w K)) = (weightedMueller w K).mat 0 0`. -/
lemma trace_weightedChoi_re {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (K : ι → JonesMatrix) :
    ((weightedChoi w K).trace).re = (weightedMueller w K).mat 0 0 := by
  rw [weightedChoi, mat_weightedMueller, Matrix.trace_sum, Complex.re_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, JonesMatrix.trace_choiMatrix_re]
  simp [Matrix.smul_apply, smul_eq_mul]

end Optics
