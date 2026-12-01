/-
Copyright (c) 2026 Mehardeep Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mehardeep Singh
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!

# Qubit Pauli channels

Qubit Pauli maps on `𝓑(Qubit)`, their Fujiwara–Algoet complete positivity characterization, and
the induced `QuantumChannel Qubit Qubit` channels.

## i. Overview

Bounded linear operators on the single-qubit Hilbert space `Qubit` form the C⋆-algebra `𝓑(Qubit)`,
which is star-algebra isomorphic to `Matrix (Fin 2) (Fin 2) ℂ` via `FiniteHilbertSpace.toOperator`.
Conjugation by each Pauli gate `Qubit.pauli μ` (`μ : Fin 4`) from
`Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli` is a unital star-algebra automorphism
`pauliConj μ : 𝓑(Qubit) →⋆ₐ[ℂ] 𝓑(Qubit)` and hence completely positive and trace-preserving. A
qubit Pauli map `QuantumMechanics.Qubit.pauliMap lx ly lz : 𝓑(Qubit) →ₗ[ℂ] 𝓑(Qubit)` is the
affine combination of these four Pauli conjugations with real weights `(1 + lx + ly + lz) / 4`,
`(1 + lx - ly - lz) / 4`, `(1 - lx + ly - lz) / 4`, and `(1 - lx - ly + lz) / 4`; it is unital,
trace-preserving, and scales `pauli 1`, `pauli 2`, and `pauli 3` by the real parameters `lx`,
`ly`, and `lz` respectively.

We prove the Fujiwara–Algoet theorem (`QuantumMechanics.Qubit.pauliMap_isCompletelyPositive_iff`):
a qubit Pauli map is completely positive on `𝓑(Qubit)` if and only if its three Pauli scaling
parameters satisfy the four tetrahedron inequalities `0 ≤ 1 + lx + ly + lz`,
`0 ≤ 1 + lx - ly - lz`, `0 ≤ 1 - lx + ly - lz`, and `0 ≤ 1 - lx - ly + lz`. Sufficiency follows
from complete positivity of the four star-algebra homomorphisms `pauliConj μ`, and necessity
follows by transporting the `2 × 2` maximally entangled Choi input along `toOperator`, applying
the block extension of `pauliMap`, and conjugating by four Bell witnesses. Every valid parameter
triple induces both a Mathlib `CompletelyPositiveMap` (`pauliCPMap`) and a
`QuantumChannel Qubit Qubit` (`pauliChannel`) via `Channel.completelyPositiveEquiv.symm`, whose
composition multiplies `(lx, ly, lz)` componentwise.

## ii. Key results

- `QuantumMechanics.Qubit.pauliConj` : conjugation by a Pauli gate `Qubit.pauli μ` as a unital
  `ℂ`-star-algebra homomorphism on `𝓑(Qubit)`.
- `QuantumMechanics.Qubit.pauliMap` : the unital trace-preserving qubit Pauli map on `𝓑(Qubit)`
  scaling `pauli 1`, `pauli 2`, and `pauli 3` by `(lx, ly, lz)`.
- `QuantumMechanics.Qubit.pauliMap_trace` : every qubit Pauli map preserves `LinearMap.trace`.
- `QuantumMechanics.Qubit.pauliMap_comp` : composition multiplies Pauli eigenvalues componentwise.
- `QuantumMechanics.Qubit.pauliMap_isCompletelyPositive_iff` : the Fujiwara–Algoet theorem
  characterizing complete positivity of a qubit Pauli map on `𝓑(Qubit)`.
- `QuantumMechanics.Qubit.pauliCPMap`, `QuantumMechanics.Qubit.pauliChannel` : the bundled
  `CompletelyPositiveMap` and `QuantumChannel Qubit Qubit`, with composition `pauliChannel_comp`.

## iii. Table of contents

- A. Pauli conjugations on the qubit
- B. Qubit Pauli maps and algebraic properties
- C. The Fujiwara–Algoet complete positivity theorem
- D. Bundled completely positive maps and quantum channels

## iv. References

* A. Fujiwara and P. Algoet, One-to-one parametrization of quantum channels, Phys. Rev. A 59,
  3290–3294 (1999). [ref: fujiwara_algoet_1999]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Cambridge
  University Press (2010). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace QuantumMechanics.Qubit

open FiniteHilbertSpace ProbabilisticTheory
open scoped CStarAlgebra ComplexOrder

noncomputable section

/-!

## A. Pauli conjugations on the qubit

-/

/-- Conjugation by a Pauli gate `Qubit.pauli μ` as a unital star-algebra homomorphism on
`𝓑(Qubit)`. -/
def pauliConj (μ : Fin 4) : 𝓑(Qubit) →⋆ₐ[ℂ] 𝓑(Qubit) where
  toFun A := pauli μ * A * pauli μ
  map_one' := by rw [mul_one, pauli_mul_self]
  map_mul' A B := by
    calc pauli μ * (A * B) * pauli μ
        = pauli μ * A * (pauli μ * pauli μ) * B * pauli μ := by
          simp only [pauli_mul_self, mul_one, mul_assoc]
      _ = (pauli μ * A * pauli μ) * (pauli μ * B * pauli μ) := by
          simp only [mul_assoc]
  map_zero' := by simp only [mul_zero, zero_mul]
  map_add' A B := by simp only [mul_add, add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      pauli_mul_self]
  map_star' A := by simp only [star_mul, (isSelfAdjoint_pauli μ).star_eq, mul_assoc]

/-- Conjugation by `pauli 0` is the identity on `𝓑(Qubit)`. -/
@[simp]
lemma pauliConj_zero (A : 𝓑(Qubit)) : pauliConj 0 A = A := by
  change pauli 0 * A * pauli 0 = A
  rw [pauli_zero, one_mul, mul_one]

/-- Matrix representation of `pauliConj 1` under `toOperator.symm`. -/
lemma toOperator_symm_pauliConj_one (A : 𝓑(Qubit)) :
    toOperator.symm (pauliConj 1 A) =
      !![0, 1; 1, 0] * toOperator.symm A * !![0, 1; 1, 0] := by
  change toOperator.symm (pauli 1 * A * pauli 1) = _
  simp only [pauli_one, map_mul, StarAlgEquiv.symm_apply_apply]

/-- Matrix representation of `pauliConj 2` under `toOperator.symm`. -/
lemma toOperator_symm_pauliConj_two (A : 𝓑(Qubit)) :
    toOperator.symm (pauliConj 2 A) =
      !![0, -Complex.I; Complex.I, 0] * toOperator.symm A * !![0, -Complex.I; Complex.I, 0] := by
  change toOperator.symm (pauli 2 * A * pauli 2) = _
  simp only [pauli_two, map_mul, StarAlgEquiv.symm_apply_apply]

/-- Matrix representation of `pauliConj 3` under `toOperator.symm`. -/
lemma toOperator_symm_pauliConj_three (A : 𝓑(Qubit)) :
    toOperator.symm (pauliConj 3 A) =
      !![1, 0; 0, -1] * toOperator.symm A * !![1, 0; 0, -1] := by
  change toOperator.symm (pauli 3 * A * pauli 3) = _
  simp only [pauli_three, map_mul, StarAlgEquiv.symm_apply_apply]

/-- Conjugation by any Pauli gate preserves the operator trace on `Qubit`. -/
lemma pauliConj_trace (μ : Fin 4) (A : 𝓑(Qubit)) :
    LinearMap.trace ℂ Qubit (pauliConj μ A).toLinearMap =
      LinearMap.trace ℂ Qubit A.toLinearMap := by
  change LinearMap.trace ℂ Qubit
      (((pauli μ).toLinearMap * A.toLinearMap) * (pauli μ).toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have hsq : (pauli μ).toLinearMap * (pauli μ).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap (pauli_mul_self μ)
  rw [← mul_assoc, hsq, one_mul]

/-!

## B. Qubit Pauli maps and algebraic properties

-/

/-- The unital, trace-preserving qubit Pauli map on `𝓑(Qubit)` scaling the Pauli gates
`pauli 1`, `pauli 2`, and `pauli 3` by three real eigenvalues. -/
def pauliMap (lx ly lz : ℝ) : 𝓑(Qubit) →ₗ[ℂ] 𝓑(Qubit) :=
  (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 0).toLinearMap +
  (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 1).toLinearMap +
  (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 2).toLinearMap +
  (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 3).toLinearMap

/-- The `(0, 0)` matrix entry of a qubit Pauli map under `toOperator.symm`. -/
lemma pauliMap_matrix_00 (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    toOperator.symm (pauliMap lx ly lz A) 0 0 =
      ((1 + lz : ℝ) : ℂ) / 2 * toOperator.symm A 0 0 +
        ((1 - lz : ℝ) : ℂ) / 2 * toOperator.symm A 1 1 := by
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
    toOperator_symm_pauliConj_two, toOperator_symm_pauliConj_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(1 - (lx : ℂ) + (ly : ℂ) - (lz : ℂ)) / 4 * toOperator.symm A 1 1) * hI

/-- The `(0, 1)` matrix entry of a qubit Pauli map under `toOperator.symm`. -/
lemma pauliMap_matrix_01 (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    toOperator.symm (pauliMap lx ly lz A) 0 1 =
      ((lx + ly : ℝ) : ℂ) / 2 * toOperator.symm A 0 1 +
        ((lx - ly : ℝ) : ℂ) / 2 * toOperator.symm A 1 0 := by
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
    toOperator_symm_pauliConj_two, toOperator_symm_pauliConj_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((1 - (lx : ℂ) + (ly : ℂ) - (lz : ℂ)) / 4 * toOperator.symm A 1 0) * hI

/-- The `(1, 0)` matrix entry of a qubit Pauli map under `toOperator.symm`. -/
lemma pauliMap_matrix_10 (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    toOperator.symm (pauliMap lx ly lz A) 1 0 =
      ((lx - ly : ℝ) : ℂ) / 2 * toOperator.symm A 0 1 +
        ((lx + ly : ℝ) : ℂ) / 2 * toOperator.symm A 1 0 := by
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
    toOperator_symm_pauliConj_two, toOperator_symm_pauliConj_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((1 - (lx : ℂ) + (ly : ℂ) - (lz : ℂ)) / 4 * toOperator.symm A 0 1) * hI

/-- The `(1, 1)` matrix entry of a qubit Pauli map under `toOperator.symm`. -/
lemma pauliMap_matrix_11 (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    toOperator.symm (pauliMap lx ly lz A) 1 1 =
      ((1 - lz : ℝ) : ℂ) / 2 * toOperator.symm A 0 0 +
        ((1 + lz : ℝ) : ℂ) / 2 * toOperator.symm A 1 1 := by
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
    toOperator_symm_pauliConj_two, toOperator_symm_pauliConj_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(1 - (lx : ℂ) + (ly : ℂ) - (lz : ℂ)) / 4 * toOperator.symm A 0 0) * hI

/-- Every qubit Pauli map is unital. -/
@[simp]
lemma pauliMap_one (lx ly lz : ℝ) : pauliMap lx ly lz 1 = 1 := by
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    map_one, ← add_smul]
  have h1 : (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) + (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) +
      (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) + (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [h1, one_smul]

/-- Every qubit Pauli map fixes `pauli 0`. -/
@[simp]
lemma pauliMap_pauli_zero (lx ly lz : ℝ) : pauliMap lx ly lz (pauli 0) = pauli 0 := by
  rw [pauli_zero, pauliMap_one]

/-- Evaluating a qubit Pauli map on `pauli 1` scales it by `lx`. -/
@[simp]
lemma pauliMap_pauli_one (lx ly lz : ℝ) :
    pauliMap lx ly lz (pauli 1) = (lx : ℂ) • pauli 1 := by
  have h1 : pauliConj 1 (pauli 1) = pauli 1 := by
    change pauli 1 * pauli 1 * pauli 1 = pauli 1
    rw [pauli_mul_self, one_mul]
  have h2 : pauliConj 2 (pauli 1) = -pauli 1 := by
    change pauli 2 * pauli 1 * pauli 2 = -pauli 1
    rw [pauli_two_mul_pauli_one, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h3 : pauliConj 3 (pauli 1) = -pauli 1 := by
    change pauli 3 * pauli 1 * pauli 3 = -pauli 1
    rw [pauli_three_mul_pauli_one, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, pauliConj_zero, h1, h2, h3]
  push_cast
  module

/-- Evaluating a qubit Pauli map on `pauli 2` scales it by `ly`. -/
@[simp]
lemma pauliMap_pauli_two (lx ly lz : ℝ) :
    pauliMap lx ly lz (pauli 2) = (ly : ℂ) • pauli 2 := by
  have h1 : pauliConj 1 (pauli 2) = -pauli 2 := by
    change pauli 1 * pauli 2 * pauli 1 = -pauli 2
    have h12 : pauli 1 * pauli 2 = -(pauli 2 * pauli 1) := by
      rw [pauli_two_mul_pauli_one, neg_neg]
    rw [h12, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h2 : pauliConj 2 (pauli 2) = pauli 2 := by
    change pauli 2 * pauli 2 * pauli 2 = pauli 2
    rw [pauli_mul_self, one_mul]
  have h3 : pauliConj 3 (pauli 2) = -pauli 2 := by
    change pauli 3 * pauli 2 * pauli 3 = -pauli 2
    rw [pauli_three_mul_pauli_two, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, pauliConj_zero, h1, h2, h3]
  push_cast
  module

/-- Evaluating a qubit Pauli map on `pauli 3` scales it by `lz`. -/
@[simp]
lemma pauliMap_pauli_three (lx ly lz : ℝ) :
    pauliMap lx ly lz (pauli 3) = (lz : ℂ) • pauli 3 := by
  have h1 : pauliConj 1 (pauli 3) = -pauli 3 := by
    change pauli 1 * pauli 3 * pauli 1 = -pauli 3
    have h13 : pauli 1 * pauli 3 = -(pauli 3 * pauli 1) := by
      rw [pauli_three_mul_pauli_one, neg_neg]
    rw [h13, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h2 : pauliConj 2 (pauli 3) = -pauli 3 := by
    change pauli 2 * pauli 3 * pauli 2 = -pauli 3
    have h23 : pauli 2 * pauli 3 = -(pauli 3 * pauli 2) := by
      rw [pauli_three_mul_pauli_two, neg_neg]
    rw [h23, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h3 : pauliConj 3 (pauli 3) = pauli 3 := by
    change pauli 3 * pauli 3 * pauli 3 = pauli 3
    rw [pauli_mul_self, one_mul]
  simp only [pauliMap, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, pauliConj_zero, h1, h2, h3]
  push_cast
  module

/-- Every qubit Pauli map preserves the operator trace on `Qubit`. -/
lemma pauliMap_trace (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    LinearMap.trace ℂ Qubit (pauliMap lx ly lz A).toLinearMap =
      LinearMap.trace ℂ Qubit A.toLinearMap := by
  change LinearMap.trace ℂ Qubit (
      (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 0 A).toLinearMap +
      (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 1 A).toLinearMap +
      (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 2 A).toLinearMap +
      (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 3 A).toLinearMap) = _
  simp only [map_add, map_smul, pauliConj_trace, smul_eq_mul]
  push_cast
  ring

/-- The qubit Pauli map with eigenvalues `(1, 1, 1)` is the identity map. -/
@[simp]
lemma pauliMap_id : pauliMap 1 1 1 = LinearMap.id := by
  apply LinearMap.ext
  intro A
  apply EquivLike.injective toOperator.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, pauliMap_matrix_00, pauliMap_matrix_01,
      pauliMap_matrix_10, pauliMap_matrix_11, LinearMap.id_apply] <;>
    push_cast <;> ring

/-- Composition of two qubit Pauli maps multiplies their Pauli eigenvalues componentwise. -/
lemma pauliMap_comp (lx₁ ly₁ lz₁ lx₂ ly₂ lz₂ : ℝ) :
    (pauliMap lx₁ ly₁ lz₁).comp (pauliMap lx₂ ly₂ lz₂) =
      pauliMap (lx₁ * lx₂) (ly₁ * ly₂) (lz₁ * lz₂) := by
  apply LinearMap.ext
  intro A
  apply EquivLike.injective toOperator.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, LinearMap.comp_apply, pauliMap_matrix_00,
      pauliMap_matrix_01, pauliMap_matrix_10, pauliMap_matrix_11] <;>
    push_cast <;> ring

/-!

## C. The Fujiwara–Algoet complete positivity theorem

-/

/-- Shorthand for the `2 × 2` complex matrix C⋆-algebra used in the Choi matrix witness. -/
private abbrev QubitMatrix : Type := CStarMatrix (Fin 2) (Fin 2) ℂ

/-- Star-algebra isomorphism between `QubitMatrix` and `𝓑(Qubit)` induced by
`FiniteHilbertSpace.toOperator`. -/
private def cstarToOperator : QubitMatrix ≃⋆ₐ[ℂ] 𝓑(Qubit) :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans (toOperator (d := Fin 2))

/-- Matrix unit in `QubitMatrix` with a single `1` entry. -/
private def qubitMatrixUnit (i j : Fin 2) : QubitMatrix :=
  CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))

/-- The `2 × 2` maximally entangled Choi input matrix `(i, j) ↦ |i⟩⟨j|` over `QubitMatrix`. -/
private def pauliChoiInput : CStarMatrix (Fin 2) (Fin 2) QubitMatrix :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => qubitMatrixUnit i j)

/-- Square-root factor whose `star V * V` equals `pauliChoiInput`. -/
private def pauliChoiFactor : CStarMatrix (Fin 2) (Fin 2) QubitMatrix :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 0 then qubitMatrixUnit 0 j else 0)

/-- The Choi input matrix is positive because it factors as `star V * V`. -/
private lemma pauliChoiInput_nonneg :
    (0 : CStarMatrix (Fin 2) (Fin 2) QubitMatrix) ≤ pauliChoiInput := by
  have h : star pauliChoiFactor * pauliChoiFactor = pauliChoiInput := by
    apply CStarMatrix.ext
    intro i j
    apply CStarMatrix.ext
    intro a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [pauliChoiFactor, pauliChoiInput, qubitMatrixUnit, CStarMatrix.mul_apply,
        CStarMatrix.star_apply, Matrix.single]
  rw [← h]
  exact star_mul_self_nonneg pauliChoiFactor

/-- Rank-one projection `|00⟩⟨00|` in `CStarMatrix (Fin 2) (Fin 2) QubitMatrix`. -/
private def pauliBellProj : CStarMatrix (Fin 2) (Fin 2) QubitMatrix :=
  CStarMatrix.ofMatrix (Matrix.single 0 0 (qubitMatrixUnit 0 0))

/-- The rank-one projection `pauliBellProj` is nonnegative because it is a self-adjoint
idempotent. -/
private lemma pauliBellProj_nonneg :
    (0 : CStarMatrix (Fin 2) (Fin 2) QubitMatrix) ≤ pauliBellProj := by
  have h : star pauliBellProj * pauliBellProj = pauliBellProj := by
    apply CStarMatrix.ext
    intro i j
    apply CStarMatrix.ext
    intro a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [pauliBellProj, qubitMatrixUnit, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        Matrix.single]
  rw [← h]
  exact star_mul_self_nonneg pauliBellProj

/-- A real multiple of `pauliBellProj` is nonnegative only if the scalar is nonnegative. -/
private lemma nonneg_of_smul_pauliBellProj_nonneg {c : ℝ}
    (hc : (0 : CStarMatrix (Fin 2) (Fin 2) QubitMatrix) ≤ c • pauliBellProj) : 0 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hneg : (0 : CStarMatrix (Fin 2) (Fin 2) QubitMatrix) ≤ (-c) • pauliBellProj :=
    smul_nonneg (neg_nonneg.mpr hlt.le) pauliBellProj_nonneg
  rw [neg_smul, Left.nonneg_neg_iff] at hneg
  have hzero : c • pauliBellProj = 0 := le_antisymm hneg hc
  have h00 : (c • pauliBellProj) 0 0 0 0 = (0 : ℂ) := by
    rw [hzero]
    rfl
  simp [pauliBellProj, qubitMatrixUnit, CStarMatrix.smul_apply, Matrix.single,
    Complex.real_smul] at h00
  linarith

/-- The four Bell witness operators in `CStarMatrix (Fin 2) (Fin 2) QubitMatrix` extracting the
four Fujiwara–Algoet quantities `1 ± lx ± ly ± lz` from the Choi matrix of a Pauli map. -/
private def pauliBellWitness (k : Fin 4) : CStarMatrix (Fin 2) (Fin 2) QubitMatrix :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j =>
    if j ≠ 0 then 0
    else match k, i with
    | 0, 0 => qubitMatrixUnit 0 0
    | 0, 1 => qubitMatrixUnit 1 0
    | 1, 0 => qubitMatrixUnit 1 0
    | 1, 1 => qubitMatrixUnit 0 0
    | 2, 0 => qubitMatrixUnit 1 0
    | 2, 1 => -qubitMatrixUnit 0 0
    | 3, 0 => qubitMatrixUnit 0 0
    | 3, 1 => -qubitMatrixUnit 1 0

/-- Conjugating the Choi matrix of a Pauli map by each Bell witness isolates the corresponding
Fujiwara–Algoet quantity times `pauliBellProj`. -/
private lemma pauliBellWitness_conj_choi (lx ly lz : ℝ) (k : Fin 4) :
    star (pauliBellWitness k) *
        ((pauliChoiInput.map cstarToOperator).map (pauliMap lx ly lz)).map cstarToOperator.symm *
        pauliBellWitness k =
      (![1 + lx + ly + lz, 1 + lx - ly - lz, 1 - lx + ly - lz, 1 - lx - ly + lz] k : ℝ) •
        pauliBellProj := by
  have hsymm (A : 𝓑(Qubit)) (a b : Fin 2) : cstarToOperator.symm A a b = toOperator.symm A a b :=
    rfl
  have hmat (M : Matrix (Fin 2) (Fin 2) ℂ) :
      toOperator.symm (cstarToOperator (CStarMatrix.ofMatrix M)) = M :=
    StarAlgEquiv.symm_apply_apply toOperator M
  apply CStarMatrix.ext
  intro i j
  apply CStarMatrix.ext
  intro a b
  fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [pauliBellWitness, pauliChoiInput, pauliBellProj, hsymm, hmat, qubitMatrixUnit,
      pauliMap_matrix_00, pauliMap_matrix_01, pauliMap_matrix_10, pauliMap_matrix_11,
      CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply,
      Matrix.single, Fin.sum_univ_two, Complex.real_smul] <;>
    ring

/-- Entrywise application of a qubit Pauli map decomposes as a real linear combination of the
four completely positive Pauli conjugations. -/
private lemma map_pauliMap_eq_sum {k : ℕ} (lx ly lz : ℝ)
    (M : CStarMatrix (Fin k) (Fin k) 𝓑(Qubit)) :
    M.map (pauliMap lx ly lz) =
      (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 0) +
      (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 1) +
      (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 2) +
      (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 3) := by
  apply CStarMatrix.ext
  intro i j
  simp only [CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, pauliMap,
    LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom]

/-- The Fujiwara–Algoet theorem: a qubit Pauli map is completely positive on `𝓑(Qubit)` if and
only if its three real Pauli eigenvalues satisfy the four tetrahedron inequalities
`0 ≤ 1 + lx + ly + lz`, `0 ≤ 1 + lx - ly - lz`, `0 ≤ 1 - lx + ly - lz`, and
`0 ≤ 1 - lx - ly + lz`. -/
theorem pauliMap_isCompletelyPositive_iff (lx ly lz : ℝ) :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) 𝓑(Qubit)),
      0 ≤ M → 0 ≤ M.map (pauliMap lx ly lz)) ↔
      0 ≤ 1 + lx + ly + lz ∧ 0 ≤ 1 + lx - ly - lz ∧
      0 ≤ 1 - lx + ly - lz ∧ 0 ≤ 1 - lx - ly + lz := by
  constructor
  · intro hCP
    have hIn : 0 ≤ pauliChoiInput.map cstarToOperator :=
      CompletelyPositiveMapClass.map_cstarMatrix_nonneg' cstarToOperator 2
        pauliChoiInput pauliChoiInput_nonneg
    have hOut : 0 ≤ (pauliChoiInput.map cstarToOperator).map (pauliMap lx ly lz) :=
      hCP 2 _ hIn
    have hChoi :
        0 ≤ ((pauliChoiInput.map cstarToOperator).map
          (pauliMap lx ly lz)).map cstarToOperator.symm :=
      CompletelyPositiveMapClass.map_cstarMatrix_nonneg' cstarToOperator.symm 2 _ hOut
    have hkey (k : Fin 4) :
        0 ≤ ![1 + lx + ly + lz, 1 + lx - ly - lz, 1 - lx + ly - lz, 1 - lx - ly + lz] k := by
      have hconj := star_left_conjugate_nonneg hChoi (pauliBellWitness k)
      rw [pauliBellWitness_conj_choi] at hconj
      exact nonneg_of_smul_pauliBellProj_nonneg hconj
    exact ⟨hkey 0, hkey 1, hkey 2, hkey 3⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ k M hM
    rw [map_pauliMap_eq_sum]
    have hterm (c : ℝ) (hc0 : 0 ≤ c) (μ : Fin 4) :
        0 ≤ (c : ℂ) • M.map (pauliConj μ) :=
      smul_nonneg (Complex.zero_le_real.mpr hc0)
        (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' (pauliConj μ) k M hM)
    exact add_nonneg
      (add_nonneg
        (add_nonneg (hterm _ (by linarith) 0) (hterm _ (by linarith) 1))
        (hterm _ (by linarith) 2))
      (hterm _ (by linarith) 3)

/-!

## D. Bundled completely positive maps and quantum channels

-/

/-- The qubit Pauli map bundled as a Mathlib `CompletelyPositiveMap` on `𝓑(Qubit)` whenever its
eigenvalues satisfy the Fujiwara–Algoet tetrahedron inequalities. -/
def pauliCPMap (lx ly lz : ℝ)
    (h₀ : 0 ≤ 1 + lx + ly + lz) (h₁ : 0 ≤ 1 + lx - ly - lz)
    (h₂ : 0 ≤ 1 - lx + ly - lz) (h₃ : 0 ≤ 1 - lx - ly + lz) :
    𝓑(Qubit) →CP 𝓑(Qubit) where
  toLinearMap := pauliMap lx ly lz
  map_cstarMatrix_nonneg' :=
    (pauliMap_isCompletelyPositive_iff lx ly lz).mpr ⟨h₀, h₁, h₂, h₃⟩

/-- Evaluating `pauliCPMap` agrees with `pauliMap`. -/
@[simp]
lemma pauliCPMap_apply (lx ly lz : ℝ)
    (h₀ : 0 ≤ 1 + lx + ly + lz) (h₁ : 0 ≤ 1 + lx - ly - lz)
    (h₂ : 0 ≤ 1 - lx + ly - lz) (h₃ : 0 ≤ 1 - lx - ly + lz) (A : 𝓑(Qubit)) :
    pauliCPMap lx ly lz h₀ h₁ h₂ h₃ A = pauliMap lx ly lz A := rfl

/-- The qubit Pauli channel bundled as a `QuantumChannel Qubit Qubit`. -/
def pauliChannel (lx ly lz : ℝ)
    (h₀ : 0 ≤ 1 + lx + ly + lz) (h₁ : 0 ≤ 1 + lx - ly - lz)
    (h₂ : 0 ≤ 1 - lx + ly - lz) (h₃ : 0 ≤ 1 - lx - ly + lz) :
    QuantumChannel Qubit Qubit :=
  Channel.completelyPositiveEquiv.symm
    ⟨pauliCPMap lx ly lz h₀ h₁ h₂ h₃, pauliMap_one lx ly lz⟩

/-- Extending a qubit Pauli quantum channel back to all operators on `Qubit` recovers its
Pauli map. -/
@[simp]
lemma pauliChannel_extend_apply (lx ly lz : ℝ)
    (h₀ : 0 ≤ 1 + lx + ly + lz) (h₁ : 0 ≤ 1 + lx - ly - lz)
    (h₂ : 0 ≤ 1 - lx + ly - lz) (h₃ : 0 ≤ 1 - lx - ly + lz) (A : 𝓑(Qubit)) :
    (pauliChannel lx ly lz h₀ h₁ h₂ h₃).1.extend A = pauliMap lx ly lz A := by
  have heq := congrArg Subtype.val
    (Channel.completelyPositiveEquiv.apply_symm_apply
      ⟨pauliCPMap lx ly lz h₀ h₁ h₂ h₃, pauliMap_one lx ly lz⟩)
  exact DFunLike.congr_fun heq A

/-- The Fujiwara–Algoet tetrahedron is closed under componentwise multiplication. -/
lemma pauli_tetrahedron_mul {lx₁ ly₁ lz₁ lx₂ ly₂ lz₂ : ℝ}
    (h₁₀ : 0 ≤ 1 + lx₁ + ly₁ + lz₁) (h₁₁ : 0 ≤ 1 + lx₁ - ly₁ - lz₁)
    (h₁₂ : 0 ≤ 1 - lx₁ + ly₁ - lz₁) (h₁₃ : 0 ≤ 1 - lx₁ - ly₁ + lz₁)
    (h₂₀ : 0 ≤ 1 + lx₂ + ly₂ + lz₂) (h₂₁ : 0 ≤ 1 + lx₂ - ly₂ - lz₂)
    (h₂₂ : 0 ≤ 1 - lx₂ + ly₂ - lz₂) (h₂₃ : 0 ≤ 1 - lx₂ - ly₂ + lz₂) :
    0 ≤ 1 + lx₁ * lx₂ + ly₁ * ly₂ + lz₁ * lz₂ ∧
    0 ≤ 1 + lx₁ * lx₂ - ly₁ * ly₂ - lz₁ * lz₂ ∧
    0 ≤ 1 - lx₁ * lx₂ + ly₁ * ly₂ - lz₁ * lz₂ ∧
    0 ≤ 1 - lx₁ * lx₂ - ly₁ * ly₂ + lz₁ * lz₂ := by
  rw [← pauliMap_isCompletelyPositive_iff]
  intro k M hM
  have h1 := (pauliMap_isCompletelyPositive_iff lx₁ ly₁ lz₁).mpr ⟨h₁₀, h₁₁, h₁₂, h₁₃⟩
  have h2 := (pauliMap_isCompletelyPositive_iff lx₂ ly₂ lz₂).mpr ⟨h₂₀, h₂₁, h₂₂, h₂₃⟩
  have hcomp : M.map (pauliMap (lx₁ * lx₂) (ly₁ * ly₂) (lz₁ * lz₂)) =
      (M.map (pauliMap lx₂ ly₂ lz₂)).map (pauliMap lx₁ ly₁ lz₁) := by
    apply CStarMatrix.ext
    intro i j
    simp only [CStarMatrix.map_apply, ← pauliMap_comp, LinearMap.comp_apply]
  rw [hcomp]
  exact h1 k _ (h2 k M hM)

/-- The Pauli channel with parameters `(1, 1, 1)` is the identity channel on `Qubit`. -/
lemma pauliChannel_id :
    (pauliChannel 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 =
      Channel.id (quantum Qubit) := by
  apply Channel.ext
  intro A
  apply Subtype.ext
  rw [Channel.id_apply, ← Channel.extend_apply, pauliChannel_extend_apply, pauliMap_id,
    LinearMap.id_apply]

/-- Composing two qubit Pauli quantum channels multiplies their Pauli parameters componentwise. -/
lemma pauliChannel_comp {lx₁ ly₁ lz₁ lx₂ ly₂ lz₂ : ℝ}
    (h₁₀ : 0 ≤ 1 + lx₁ + ly₁ + lz₁) (h₁₁ : 0 ≤ 1 + lx₁ - ly₁ - lz₁)
    (h₁₂ : 0 ≤ 1 - lx₁ + ly₁ - lz₁) (h₁₃ : 0 ≤ 1 - lx₁ - ly₁ + lz₁)
    (h₂₀ : 0 ≤ 1 + lx₂ + ly₂ + lz₂) (h₂₁ : 0 ≤ 1 + lx₂ - ly₂ - lz₂)
    (h₂₂ : 0 ≤ 1 - lx₂ + ly₂ - lz₂) (h₂₃ : 0 ≤ 1 - lx₂ - ly₂ + lz₂) :
    (pauliChannel lx₁ ly₁ lz₁ h₁₀ h₁₁ h₁₂ h₁₃).1.comp
        (pauliChannel lx₂ ly₂ lz₂ h₂₀ h₂₁ h₂₂ h₂₃).1 =
      (pauliChannel (lx₁ * lx₂) (ly₁ * ly₂) (lz₁ * lz₂)
        (pauli_tetrahedron_mul h₁₀ h₁₁ h₁₂ h₁₃ h₂₀ h₂₁ h₂₂ h₂₃).1
        (pauli_tetrahedron_mul h₁₀ h₁₁ h₁₂ h₁₃ h₂₀ h₂₁ h₂₂ h₂₃).2.1
        (pauli_tetrahedron_mul h₁₀ h₁₁ h₁₂ h₁₃ h₂₀ h₂₁ h₂₂ h₂₃).2.2.1
        (pauli_tetrahedron_mul h₁₀ h₁₁ h₁₂ h₁₃ h₂₀ h₂₁ h₂₂ h₂₃).2.2.2).1 := by
  apply Channel.ext
  intro A
  apply Subtype.ext
  rw [Channel.comp_apply, ← Channel.extend_apply, ← Channel.extend_apply, ← Channel.extend_apply,
    pauliChannel_extend_apply, pauliChannel_extend_apply, pauliChannel_extend_apply]
  exact DFunLike.congr_fun (pauliMap_comp lx₁ ly₁ lz₁ lx₂ ly₂ lz₂) (A : 𝓑(Qubit))

end

end QuantumMechanics.Qubit
