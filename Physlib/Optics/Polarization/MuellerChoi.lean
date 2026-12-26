/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.MuellerMixture
public import Mathlib.Analysis.Matrix.Order

/-!

# Choi criterion for incoherent Jones mixtures

A Mueller response is a finite Jones mixture exactly when its Choi matrix is positive semidefinite.

## i. Overview

We use the unnormalized Choi matrix indexed by pairs (output, input). The coherency
convention is `C₀₁ = (S₂ - i S₃) / 2`. The four real columns are responses to half the
Pauli matrices I, Z, X, Y. Combining these columns gives the response to each matrix unit.

The construction is defined even on an arbitrary real array. Positivity supplies a Gram
factor whose four columns can be reshaped into Jones systems. It entails preservation
of the Stokes cone, without an assumption that the device is passive.

## ii. Key results

- `Optics.MuellerMatrix.choi_jones` gives an outer product for a deterministic response.
- `Optics.MuellerMatrix.choi_posSemidef_iff` tests an existing Mueller action.
- `Optics.MuellerMatrix.rawChoi_posSemidef_iff` tests an unbundled real matrix.
- `Optics.MuellerMatrix.exists_four_jones` bounds the number of summands.

## iii. Table of contents

- A. The output-first Choi matrix
- B. Hermiticity and injectivity
- C. Jones responses and positive sums
- D. Four-term realization

## iv. References

The matrix reconstruction uses the convention in `Physlib.Optics.Polarization.Mueller`.
The Gram factorization uses `CStarAlgebra.nonneg_iff_eq_mul_star_self` in Mathlib.

-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder NNReal

noncomputable section

namespace Optics
namespace MuellerMatrix

/-!

## A. The output-first Choi matrix

-/

/-- Paired indices of the unnormalized Choi matrix, output index first. -/
abbrev ChoiIndex := Fin 2 × Fin 2

/-- A real array of Stokes coordinates, without any preservation assumption. -/
abbrev Raw := Matrix (Fin 4) (Fin 4) ℝ

/-- Apply the coherency coordinate map to a column even if that column is unphysical. -/
def responseColumn (A : Raw) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  JonesMatrix.rawToCoherency (fun r => A r k)

/-- Unnormalized output-first Choi matrix on arbitrary real arrays. -/
def rawChoi (A : Raw) : Matrix ChoiIndex ChoiIndex ℂ :=
  Matrix.of fun p q =>
    let c := fun k => responseColumn A k p.1 q.1
    !![c 0 + c 1, c 2 + Complex.I * c 3;
       c 2 - Complex.I * c 3, c 0 - c 1] p.2 q.2

/-- Unnormalized Choi matrix of a cone-preserving Mueller action. -/
def choi (M : MuellerMatrix) : Matrix ChoiIndex ChoiIndex ℂ := rawChoi M.mat

lemma rawChoi_mat (M : MuellerMatrix) : rawChoi M.mat = choi M := rfl

/-- The trace convention fixes the factor of two relative to the normalized matrix. -/
lemma trace_choi (M : MuellerMatrix) : (choi M).trace = 2 * (M.mat 0 0 : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [Matrix.diag, Fin.sum_univ_two, choi, rawChoi, responseColumn, JonesMatrix.rawToCoherency]
  ring

/-- The quadratic form on the antisymmetric vector e₀₁ - e₁₀ recovers the
diagonal witness, including its sign. -/
lemma choi_antisymmetric (M : MuellerMatrix) :
    choi M (0, 1) (0, 1) - choi M (0, 1) (1, 0) -
      choi M (1, 0) (0, 1) + choi M (1, 0) (1, 0) = (mixtureWitness M : ℂ) := by
  apply Complex.ext <;>
    simp [mixtureWitness, rawMixtureWitness, choi, rawChoi, responseColumn,
      JonesMatrix.rawToCoherency] <;> ring

/-!

## B. Hermiticity and injectivity

-/

private lemma raw_hermitian (v : Fin 4 → ℝ) :
    (JonesMatrix.rawToCoherency v).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [JonesMatrix.rawToCoherency]

private lemma raw_right_inverse {C : Matrix (Fin 2) (Fin 2) ℂ} (h : C.IsHermitian) :
    JonesMatrix.rawToCoherency (JonesMatrix.rawToStokes C) = C := by
  have hd (i : Fin 2) : ((C i i).re : ℂ) = C i i := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using h.apply i i
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [JonesMatrix.rawToCoherency, JonesMatrix.rawToStokes, hd]
  · apply Complex.ext <;> simp [JonesMatrix.rawToCoherency, JonesMatrix.rawToStokes]
  · change JonesMatrix.rawToCoherency (JonesMatrix.rawToStokes C) 1 0 = C 1 0
    rw [← h.apply 1 0]
    apply Complex.ext <;> simp [JonesMatrix.rawToCoherency, JonesMatrix.rawToStokes]
    ring
  · simp [JonesMatrix.rawToCoherency, JonesMatrix.rawToStokes, hd]

lemma choi_isHermitian (M : MuellerMatrix) : (choi M).IsHermitian := by
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  have h (k : Fin 4) : star (responseColumn M.mat k b a) = responseColumn M.mat k a b :=
    (raw_hermitian (fun r => M.mat r k)).apply a b
  have hi : star Complex.I = -Complex.I := by simp
  fin_cases i <;> fin_cases j <;>
    simp [choi, rawChoi, h, hi, sub_eq_add_neg]

private lemma column_inverse (A : Raw) (k : Fin 4) :
    JonesMatrix.rawToStokes (responseColumn A k) = fun r => A r k := by
  funext i
  fin_cases i <;>
    simp [responseColumn, JonesMatrix.rawToCoherency, JonesMatrix.rawToStokes] <;> ring

/-- The four blocks determine the columns without assuming a cone-preserving action. -/
lemma rawChoi_injective : Function.Injective rawChoi := by
  intro A D h
  have hc (k : Fin 4) : responseColumn A k = responseColumn D k := by
    apply Matrix.ext
    intro a b
    have h00 := congrArg (fun T : Matrix ChoiIndex ChoiIndex ℂ => T (a, 0) (b, 0)) h
    have h11 := congrArg (fun T : Matrix ChoiIndex ChoiIndex ℂ => T (a, 1) (b, 1)) h
    have h01 := congrArg (fun T : Matrix ChoiIndex ChoiIndex ℂ => T (a, 0) (b, 1)) h
    have h10 := congrArg (fun T : Matrix ChoiIndex ChoiIndex ℂ => T (a, 1) (b, 0)) h
    simp [rawChoi] at h00 h11 h01 h10
    fin_cases k
    · change responseColumn A 0 a b = responseColumn D 0 a b
      linear_combination h00 / 2 + h11 / 2
    · change responseColumn A 1 a b = responseColumn D 1 a b
      linear_combination h00 / 2 - h11 / 2
    · change responseColumn A 2 a b = responseColumn D 2 a b
      linear_combination h01 / 2 + h10 / 2
    · change responseColumn A 3 a b = responseColumn D 3 a b
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination h01 / 2 - h10 / 2
  ext r k
  have he := congrArg JonesMatrix.rawToStokes (hc k)
  rw [column_inverse, column_inverse] at he
  exact congrFun he r

lemma choi_injective : Function.Injective choi := by
  intro M N h
  exact MuellerMatrix.ext (rawChoi_injective h)

/-!

## C. Jones responses and positive sums

-/

private lemma response_add (M N : MuellerMatrix) (k : Fin 4) :
    responseColumn (M.mat + N.mat) k = responseColumn M.mat k + responseColumn N.mat k :=
  map_add JonesMatrix.rawToCoherency (fun r => M.mat r k) (fun r => N.mat r k)

private lemma response_smul (a : ℝ≥0) (M : MuellerMatrix) (k : Fin 4) :
    responseColumn ((a : ℝ) • M.mat) k = (a : ℝ) • responseColumn M.mat k :=
  map_smul JonesMatrix.rawToCoherency (a : ℝ) (fun r => M.mat r k)

lemma choi_add (M N : MuellerMatrix) : choi (M + N) = choi M + choi N := by
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  fin_cases i <;> fin_cases j <;> simp [choi, rawChoi, response_add] <;> ring

lemma choi_smul (a : ℝ≥0) (M : MuellerMatrix) : choi (a • M) = (a : ℝ) • choi M := by
  apply Matrix.ext
  rintro ⟨r, i⟩ ⟨s, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [choi, rawChoi, response_smul, Complex.real_smul] <;> ring

lemma choi_sum {ι : Type*} (s : Finset ι) (M : ι → MuellerMatrix) :
    choi (∑ k ∈ s, M k) = ∑ k ∈ s, choi (M k) := by
  let f : MuellerMatrix →+ Matrix ChoiIndex ChoiIndex ℂ :=
    { toFun := choi
      map_add' := choi_add
      map_zero' := by simpa using choi_smul 0 0 }
  exact map_sum f M s

/-- The deterministic response is a congruence on each half-Pauli column. -/
lemma response_jones (J : JonesMatrix) (k : Fin 4) :
    responseColumn J.toMueller.mat k =
      J.mat * JonesMatrix.rawToCoherency (Pi.single k 1) * J.matᴴ := by
  unfold responseColumn
  simp only [JonesMatrix.toMueller, JonesMatrix.toMuellerMat, LinearMap.toMatrix'_apply]
  apply raw_right_inverse
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (raw_hermitian _)

/-- Row-major vectorization of the optical Jones matrix. -/
def jonesVec (J : JonesMatrix) (p : ChoiIndex) : ℂ := J.mat p.1 p.2

/-- An exact outer product, including singular Jones matrices and the zero system. -/
lemma choi_jones (J : JonesMatrix) :
    choi J.toMueller = Matrix.vecMulVec (jonesVec J) (star (jonesVec J)) := by
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [choi, rawChoi, response_jones, JonesMatrix.rawToCoherency, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMulVec, jonesVec] <;> ring

lemma IsMixture.choi_posSemidef {M : MuellerMatrix} (h : IsMixture M) :
    (choi M).PosSemidef := by
  obtain ⟨n, a, J, rfl⟩ := h
  rw [← Matrix.nonneg_iff_posSemidef, choi_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [choi_smul, choi_jones]
  exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (a i).coe_nonneg).nonneg

/-!

## D. Four-term realization

-/

/-- A Gram factor of the raw array builds an actual Physlib Mueller action. -/
lemma exists_four_of_rawChoi {A : Raw} (h : (rawChoi A).PosSemidef) :
    ∃ J : Fin 4 → JonesMatrix, A = (∑ k, (J k).toMueller).mat := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg
  let J : ChoiIndex → JonesMatrix := fun k => ⟨Matrix.of fun a i => B (a, i) k⟩
  let M := ∑ k, (J k).toMueller
  have hm : rawChoi A = choi M := by
    unfold M
    rw [hB, choi_sum]
    ext p q
    simp [Matrix.sum_apply, choi_jones, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.vecMulVec, jonesVec, J]
  let e : Fin 4 ≃ ChoiIndex := (@finProdFinEquiv 2 2).symm
  refine ⟨fun k => J (e k), ?_⟩
  rw [show (∑ k, (J (e k)).toMueller) = M from e.sum_comp (fun k => (J k).toMueller)]
  exact rawChoi_injective hm

/-- A positive Choi matrix gives a realization with at most four Jones systems.
Some fields may vanish. No minimality claim is made. -/
lemma exists_four_jones {M : MuellerMatrix} (h : (choi M).PosSemidef) :
    ∃ J : Fin 4 → JonesMatrix, M = ∑ k, (J k).toMueller := by
  obtain ⟨J, he⟩ := exists_four_of_rawChoi (A := M.mat) h
  exact ⟨J, MuellerMatrix.ext he⟩

/-- The optical Choi criterion for the Physlib Jones homomorphism. -/
lemma choi_posSemidef_iff (M : MuellerMatrix) : (choi M).PosSemidef ↔ IsMixture M := by
  refine ⟨fun h => ?_, IsMixture.choi_posSemidef⟩
  obtain ⟨J, hJ⟩ := exists_four_jones h
  exact ⟨4, fun _ => 1, J, by simpa using hJ⟩

/-- Equivalently, all four real eigenvalues of the Hermitian Choi matrix
are nonnegative. -/
lemma isMixture_iff_choi_eigenvalues_nonneg (M : MuellerMatrix) :
    IsMixture M ↔ 0 ≤ (choi_isHermitian M).eigenvalues :=
  (choi_posSemidef_iff M).symm.trans (choi_isHermitian M).posSemidef_iff_eigenvalues_nonneg

/-- Realizability test on a real array, before assuming it maps physical states to
physical states. -/
lemma rawChoi_posSemidef_iff (A : Raw) :
    (rawChoi A).PosSemidef ↔ ∃ M : MuellerMatrix, A = M.mat ∧ M.IsMixture := by
  constructor
  · intro h
    obtain ⟨J, he⟩ := exists_four_of_rawChoi h
    exact ⟨_, he, 4, fun _ => 1, J, by simp⟩
  · rintro ⟨M, rfl, h⟩
    exact h.choi_posSemidef

end MuellerMatrix
end Optics

end
