/-
Copyright (c) 2026 Mehardeep Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mehardeep Singh
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!

# Qubit Pauli channels

The Fujiwara–Algoet tetrahedron, qubit Pauli maps on `𝓑(Qubit)`, their complete positivity
characterization, and the induced `QuantumChannel Qubit Qubit` channels.

## i. Overview

Bounded linear operators on the single-qubit Hilbert space `Qubit` form the C⋆-algebra `𝓑(Qubit)`,
which is star-algebra isomorphic to `Matrix (Fin 2) (Fin 2) ℂ` via `FiniteHilbertSpace.toOperator`
and to `CStarMatrix (Fin 2) (Fin 2) ℂ` via `FiniteHilbertSpace.cstarToOperator`.

The file is organized around four definitions:

1. `QuantumMechanics.Qubit.IsFujiwaraAlgoetTetrahedron`: the predicate on three real parameters
   `(lx, ly, lz)` cutting out the closed tetrahedron `0 ≤ 1 + lx + ly + lz`,
   `0 ≤ 1 + lx - ly - lz`, `0 ≤ 1 - lx + ly - lz`, `0 ≤ 1 - lx - ly + lz`. It contains the
   identity vertex `(1, 1, 1)`, the depolarizing segment `[-1/3, 1]`, is contained in `[-1, 1]³`,
   is convex, and is closed under componentwise multiplication.
2. `QuantumMechanics.Qubit.pauliConj`: conjugation by a Pauli gate `Qubit.pauli μ` (`μ : Fin 4`)
   as a unital star-algebra automorphism of `𝓑(Qubit)`, which is completely positive and
   trace-preserving.
3. `QuantumMechanics.Qubit.pauliMap`: the unital, trace-preserving qubit Pauli map on `𝓑(Qubit)`,
   defined as an affine combination of the four Pauli conjugations scaling `pauli 1`, `pauli 2`,
   and `pauli 3` by `lx`, `ly`, and `lz`. It is completely positive if and only if
   `IsFujiwaraAlgoetTetrahedron lx ly lz` (`pauliMap_isCompletelyPositive_iff`): sufficiency
   follows from complete positivity of the four Pauli conjugations, and necessity follows by
   evaluating `pauliMap` on the canonical positive Choi input
   `cstarMatrix_toOperator_single_nonneg`, transporting to `CStarMatrix` along
   `cstarToOperator.symm`, and conjugating by four Bell witnesses.
4. `QuantumMechanics.Qubit.pauliChannel`: the bundled `QuantumChannel Qubit Qubit` built via
   `Channel.completelyPositiveEquiv.symm`, whose composition multiplies the three Pauli eigenvalues
   componentwise.

## ii. Key results

- `QuantumMechanics.Qubit.IsFujiwaraAlgoetTetrahedron` : the Fujiwara–Algoet tetrahedron
  predicate, with closure under multiplication (`IsFujiwaraAlgoetTetrahedron.mul`) and convex
  combinations (`IsFujiwaraAlgoetTetrahedron.convex`).
- `QuantumMechanics.Qubit.pauliConj` : conjugation by a Pauli gate as a unital `ℂ`-star-algebra
  homomorphism on `𝓑(Qubit)`.
- `QuantumMechanics.Qubit.pauliMap` : the unital trace-preserving qubit Pauli map on `𝓑(Qubit)`.
- `QuantumMechanics.Qubit.pauliMap_trace` : every qubit Pauli map preserves `LinearMap.trace`.
- `QuantumMechanics.Qubit.pauliMap_comp` : composition multiplies Pauli eigenvalues componentwise.
- `QuantumMechanics.Qubit.pauliMap_isCompletelyPositive_iff` : the Fujiwara–Algoet complete
  positivity characterization of qubit Pauli maps on `𝓑(Qubit)`.
- `QuantumMechanics.Qubit.pauliChannel` : the bundled `QuantumChannel Qubit Qubit`, with identity
  `pauliChannel_id` and composition `pauliChannel_comp`.

## iii. Table of contents

- A. The Fujiwara–Algoet tetrahedron
- B. Pauli conjugations
- C. Qubit Pauli maps
  - C.1. Matrix entries and algebraic properties
  - C.2. Complete positivity
- D. Qubit Pauli quantum channels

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

## A. The Fujiwara–Algoet tetrahedron

-/

/-- The Fujiwara–Algoet tetrahedron condition on the three real Pauli eigenvalues of a qubit
Pauli map. -/
def IsFujiwaraAlgoetTetrahedron (lx ly lz : ℝ) : Prop :=
  0 ≤ 1 + lx + ly + lz ∧ 0 ≤ 1 + lx - ly - lz ∧
  0 ≤ 1 - lx + ly - lz ∧ 0 ≤ 1 - lx - ly + lz

namespace IsFujiwaraAlgoetTetrahedron

/-- The identity Pauli parameters `(1, 1, 1)` lie in the Fujiwara–Algoet tetrahedron. -/
lemma one : IsFujiwaraAlgoetTetrahedron 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The completely depolarizing parameters `(0, 0, 0)` lie in the Fujiwara–Algoet tetrahedron. -/
lemma zero : IsFujiwaraAlgoetTetrahedron 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Isotropic depolarizing parameters `(p, p, p)` lie in the Fujiwara–Algoet tetrahedron whenever
`-1 / 3 ≤ p ≤ 1`. -/
lemma depolarizing {p : ℝ} (hlo : -(1 / 3 : ℝ) ≤ p) (hhi : p ≤ 1) :
    IsFujiwaraAlgoetTetrahedron p p p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Every parameter triple in the Fujiwara–Algoet tetrahedron lies in the closed unit cube
`[-1, 1]³`. -/
lemma abs_le_one {lx ly lz : ℝ} (h : IsFujiwaraAlgoetTetrahedron lx ly lz) :
    |lx| ≤ 1 ∧ |ly| ≤ 1 ∧ |lz| ≤ 1 := by
  rcases h with ⟨h₀, h₁, h₂, h₃⟩
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The Fujiwara–Algoet tetrahedron is closed under componentwise multiplication. -/
lemma mul {lx₁ ly₁ lz₁ lx₂ ly₂ lz₂ : ℝ}
    (h₁ : IsFujiwaraAlgoetTetrahedron lx₁ ly₁ lz₁)
    (h₂ : IsFujiwaraAlgoetTetrahedron lx₂ ly₂ lz₂) :
    IsFujiwaraAlgoetTetrahedron (lx₁ * lx₂) (ly₁ * ly₂) (lz₁ * lz₂) := by
  rcases h₁ with ⟨a₀, a₁, a₂, a₃⟩
  rcases h₂ with ⟨b₀, b₁, b₂, b₃⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg a₀ b₀, mul_nonneg a₁ b₁, mul_nonneg a₂ b₂, mul_nonneg a₃ b₃]
  · nlinarith [mul_nonneg a₀ b₁, mul_nonneg a₁ b₀, mul_nonneg a₂ b₃, mul_nonneg a₃ b₂]
  · nlinarith [mul_nonneg a₀ b₂, mul_nonneg a₁ b₃, mul_nonneg a₂ b₀, mul_nonneg a₃ b₁]
  · nlinarith [mul_nonneg a₀ b₃, mul_nonneg a₁ b₂, mul_nonneg a₂ b₁, mul_nonneg a₃ b₀]

/-- The Fujiwara–Algoet tetrahedron is convex. -/
lemma convex {lx₁ ly₁ lz₁ lx₂ ly₂ lz₂ t : ℝ}
    (h₁ : IsFujiwaraAlgoetTetrahedron lx₁ ly₁ lz₁)
    (h₂ : IsFujiwaraAlgoetTetrahedron lx₂ ly₂ lz₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFujiwaraAlgoetTetrahedron
      ((1 - t) * lx₁ + t * lx₂)
      ((1 - t) * ly₁ + t * ly₂)
      ((1 - t) * lz₁ + t * lz₂) := by
  rcases h₁ with ⟨a₀, a₁, a₂, a₃⟩
  rcases h₂ with ⟨b₀, b₁, b₂, b₃⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h1t a₀, mul_nonneg ht0 b₀]
  · nlinarith [mul_nonneg h1t a₁, mul_nonneg ht0 b₁]
  · nlinarith [mul_nonneg h1t a₂, mul_nonneg ht0 b₂]
  · nlinarith [mul_nonneg h1t a₃, mul_nonneg ht0 b₃]

end IsFujiwaraAlgoetTetrahedron

/-!

## B. Pauli conjugations

-/

/-- Conjugation by a Pauli gate as a unital star-algebra homomorphism on `𝓑(Qubit)`. -/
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

/-- Action of Pauli conjugation on a bounded operator on `Qubit`. -/
lemma pauliConj_apply (μ : Fin 4) (A : 𝓑(Qubit)) :
    pauliConj μ A = pauli μ * A * pauli μ := rfl

/-- Conjugation by the identity Pauli gate `pauli 0` is the identity on `𝓑(Qubit)`. -/
@[simp]
lemma pauliConj_zero (A : 𝓑(Qubit)) : pauliConj 0 A = A := by
  rw [pauliConj_apply, pauli_zero, one_mul, mul_one]

/-- Matrix representation of Pauli conjugation by `pauli 1` under `toOperator.symm`. -/
lemma toOperator_symm_pauliConj_one (A : 𝓑(Qubit)) :
    toOperator.symm (pauliConj 1 A) =
      !![0, 1; 1, 0] * toOperator.symm A * !![0, 1; 1, 0] := by
  rw [pauliConj_apply]
  simp only [pauli_one, map_mul, StarAlgEquiv.symm_apply_apply]

/-- Matrix representation of Pauli conjugation by `pauli 2` under `toOperator.symm`. -/
lemma toOperator_symm_pauliConj_two (A : 𝓑(Qubit)) :
    toOperator.symm (pauliConj 2 A) =
      !![0, -Complex.I; Complex.I, 0] * toOperator.symm A * !![0, -Complex.I; Complex.I, 0] := by
  rw [pauliConj_apply]
  simp only [pauli_two, map_mul, StarAlgEquiv.symm_apply_apply]

/-- Matrix representation of Pauli conjugation by `pauli 3` under `toOperator.symm`. -/
lemma toOperator_symm_pauliConj_three (A : 𝓑(Qubit)) :
    toOperator.symm (pauliConj 3 A) =
      !![1, 0; 0, -1] * toOperator.symm A * !![1, 0; 0, -1] := by
  rw [pauliConj_apply]
  simp only [pauli_three, map_mul, StarAlgEquiv.symm_apply_apply]

/-- Conjugation by any Pauli gate preserves the operator trace on `Qubit`. -/
lemma pauliConj_trace (μ : Fin 4) (A : 𝓑(Qubit)) :
    LinearMap.trace ℂ Qubit (pauliConj μ A).toLinearMap =
      LinearMap.trace ℂ Qubit A.toLinearMap := by
  have hmul : (pauliConj μ A).toLinearMap =
      (pauli μ).toLinearMap * A.toLinearMap * (pauli μ).toLinearMap := rfl
  have hsq : (pauli μ).toLinearMap * (pauli μ).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap (pauli_mul_self μ)
  rw [hmul, LinearMap.trace_mul_comm, ← mul_assoc, hsq, one_mul]

/-!

## C. Qubit Pauli maps

### C.1. Matrix entries and algebraic properties

-/

/-- The unital, trace-preserving qubit Pauli map on `𝓑(Qubit)` scaling `pauli 1`, `pauli 2`, and
`pauli 3` by three real eigenvalues. -/
def pauliMap (lx ly lz : ℝ) : 𝓑(Qubit) →ₗ[ℂ] 𝓑(Qubit) :=
  (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 0).toLinearMap +
  (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 1).toLinearMap +
  (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 2).toLinearMap +
  (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 3).toLinearMap

/-- Action of a qubit Pauli map as an affine combination of the four Pauli conjugations. -/
lemma pauliMap_apply (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    pauliMap lx ly lz A =
      (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • pauliConj 0 A +
      (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • pauliConj 1 A +
      (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • pauliConj 2 A +
      (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • pauliConj 3 A := rfl

/-- The `(0, 0)` matrix entry of a qubit Pauli map under `toOperator.symm`. -/
lemma pauliMap_matrix_00 (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    toOperator.symm (pauliMap lx ly lz A) 0 0 =
      ((1 + lz : ℝ) : ℂ) / 2 * toOperator.symm A 0 0 +
        ((1 - lz : ℝ) : ℂ) / 2 * toOperator.symm A 1 1 := by
  rw [pauliMap_apply]
  simp only [map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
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
  rw [pauliMap_apply]
  simp only [map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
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
  rw [pauliMap_apply]
  simp only [map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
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
  rw [pauliMap_apply]
  simp only [map_add, map_smul, pauliConj_zero, toOperator_symm_pauliConj_one,
    toOperator_symm_pauliConj_two, toOperator_symm_pauliConj_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(1 - (lx : ℂ) + (ly : ℂ) - (lz : ℂ)) / 4 * toOperator.symm A 0 0) * hI

/-- Matrix entries of a qubit Pauli map applied to a standard matrix unit. -/
lemma toOperator_symm_pauliMap_single (lx ly lz : ℝ) (p q a b : Fin 2) :
    toOperator.symm (pauliMap lx ly lz (toOperator (Matrix.single p q 1))) a b =
      match p, q, a, b with
      | 0, 0, 0, 0 => ((1 + lz : ℝ) : ℂ) / 2
      | 0, 0, 1, 1 => ((1 - lz : ℝ) : ℂ) / 2
      | 0, 1, 0, 1 => ((lx + ly : ℝ) : ℂ) / 2
      | 0, 1, 1, 0 => ((lx - ly : ℝ) : ℂ) / 2
      | 1, 0, 0, 1 => ((lx - ly : ℝ) : ℂ) / 2
      | 1, 0, 1, 0 => ((lx + ly : ℝ) : ℂ) / 2
      | 1, 1, 0, 0 => ((1 - lz : ℝ) : ℂ) / 2
      | 1, 1, 1, 1 => ((1 + lz : ℝ) : ℂ) / 2
      | _, _, _, _ => 0 := by
  fin_cases p <;> fin_cases q <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMap_matrix_00, pauliMap_matrix_01, pauliMap_matrix_10, pauliMap_matrix_11,
      Matrix.single]

/-- Every qubit Pauli map is unital. -/
@[simp]
lemma pauliMap_one (lx ly lz : ℝ) : pauliMap lx ly lz 1 = 1 := by
  rw [pauliMap_apply]
  simp only [map_one]
  push_cast
  module

/-- Every qubit Pauli map fixes `pauli 0`. -/
@[simp]
lemma pauliMap_pauli_zero (lx ly lz : ℝ) : pauliMap lx ly lz (pauli 0) = pauli 0 := by
  rw [pauli_zero, pauliMap_one]

/-- A qubit Pauli map scales `pauli 1` by its first real eigenvalue. -/
@[simp]
lemma pauliMap_pauli_one (lx ly lz : ℝ) :
    pauliMap lx ly lz (pauli 1) = (lx : ℂ) • pauli 1 := by
  have h1 : pauliConj 1 (pauli 1) = pauli 1 := by
    rw [pauliConj_apply, pauli_mul_self, one_mul]
  have h2 : pauliConj 2 (pauli 1) = -pauli 1 := by
    rw [pauliConj_apply, pauli_two_mul_pauli_one, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h3 : pauliConj 3 (pauli 1) = -pauli 1 := by
    rw [pauliConj_apply, pauli_three_mul_pauli_one, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  rw [pauliMap_apply, pauliConj_zero, h1, h2, h3]
  push_cast
  module

/-- A qubit Pauli map scales `pauli 2` by its second real eigenvalue. -/
@[simp]
lemma pauliMap_pauli_two (lx ly lz : ℝ) :
    pauliMap lx ly lz (pauli 2) = (ly : ℂ) • pauli 2 := by
  have h1 : pauliConj 1 (pauli 2) = -pauli 2 := by
    have h12 : pauli 1 * pauli 2 = -(pauli 2 * pauli 1) := by
      rw [pauli_two_mul_pauli_one, neg_neg]
    rw [pauliConj_apply, h12, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h2 : pauliConj 2 (pauli 2) = pauli 2 := by
    rw [pauliConj_apply, pauli_mul_self, one_mul]
  have h3 : pauliConj 3 (pauli 2) = -pauli 2 := by
    rw [pauliConj_apply, pauli_three_mul_pauli_two, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  rw [pauliMap_apply, pauliConj_zero, h1, h2, h3]
  push_cast
  module

/-- A qubit Pauli map scales `pauli 3` by its third real eigenvalue. -/
@[simp]
lemma pauliMap_pauli_three (lx ly lz : ℝ) :
    pauliMap lx ly lz (pauli 3) = (lz : ℂ) • pauli 3 := by
  have h1 : pauliConj 1 (pauli 3) = -pauli 3 := by
    have h13 : pauli 1 * pauli 3 = -(pauli 3 * pauli 1) := by
      rw [pauli_three_mul_pauli_one, neg_neg]
    rw [pauliConj_apply, h13, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h2 : pauliConj 2 (pauli 3) = -pauli 3 := by
    have h23 : pauli 2 * pauli 3 = -(pauli 3 * pauli 2) := by
      rw [pauli_three_mul_pauli_two, neg_neg]
    rw [pauliConj_apply, h23, neg_mul, mul_assoc, pauli_mul_self, mul_one]
  have h3 : pauliConj 3 (pauli 3) = pauli 3 := by
    rw [pauliConj_apply, pauli_mul_self, one_mul]
  rw [pauliMap_apply, pauliConj_zero, h1, h2, h3]
  push_cast
  module

/-- Every qubit Pauli map preserves the operator trace on `Qubit`. -/
lemma pauliMap_trace (lx ly lz : ℝ) (A : 𝓑(Qubit)) :
    LinearMap.trace ℂ Qubit (pauliMap lx ly lz A).toLinearMap =
      LinearMap.trace ℂ Qubit A.toLinearMap := by
  have hlin : (pauliMap lx ly lz A).toLinearMap =
      (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 0 A).toLinearMap +
      (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 1 A).toLinearMap +
      (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • (pauliConj 2 A).toLinearMap +
      (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • (pauliConj 3 A).toLinearMap := by
    rw [pauliMap_apply]
    rfl
  rw [hlin]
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

### C.2. Complete positivity

-/

/-- Entrywise application of a qubit Pauli map to a block matrix of qubit operators decomposes as
a linear combination of the four Pauli conjugations. -/
lemma map_pauliMap_eq_sum {k : ℕ} (lx ly lz : ℝ)
    (M : CStarMatrix (Fin k) (Fin k) 𝓑(Qubit)) :
    M.map (pauliMap lx ly lz) =
      (((1 + lx + ly + lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 0) +
      (((1 + lx - ly - lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 1) +
      (((1 - lx + ly - lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 2) +
      (((1 - lx - ly + lz) / 4 : ℝ) : ℂ) • M.map (pauliConj 3) := by
  apply CStarMatrix.ext
  intro i j
  simp only [CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, pauliMap_apply]

/-- If the Choi matrix of a qubit Pauli map is positive, then its three Pauli eigenvalues lie in
the Fujiwara–Algoet tetrahedron. -/
lemma pauliMap_isFujiwaraAlgoetTetrahedron_of_choi_nonneg (lx ly lz : ℝ)
    (hChoi : 0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 =>
      toOperator (Matrix.single i j (1 : ℂ)))).map (pauliMap lx ly lz)) :
    IsFujiwaraAlgoetTetrahedron lx ly lz := by
  have hChoiMat : 0 ≤ ((CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 =>
      toOperator (Matrix.single i j (1 : ℂ)))).map (pauliMap lx ly lz)).map
        cstarToOperator.symm :=
    CompletelyPositiveMapClass.map_cstarMatrix_nonneg' cstarToOperator.symm 2 _ hChoi
  have hkey (k : Fin 4) :
      0 ≤ ![1 + lx + ly + lz, 1 + lx - ly - lz, 1 - lx + ly - lz, 1 - lx - ly + lz] k := by
    let e00 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 0 1)
    let e10 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 0 1)
    let W : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      CStarMatrix.ofMatrix <| Matrix.of fun i j =>
        if j ≠ 0 then 0 else ![![e00, e10], ![e10, e00], ![e10, -e00], ![e00, -e10]] k i
    have hdiag : (0 : ℂ) ≤ (star W *
        (((CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 =>
          toOperator (Matrix.single i j (1 : ℂ)))).map (pauliMap lx ly lz)).map
            cstarToOperator.symm) * W) 0 0 0 0 :=
      CStarMatrix.nonneg_apply_self
        (CStarMatrix.nonneg_apply_self (star_left_conjugate_nonneg hChoiMat W) 0) 0
    have heval : (star W *
        (((CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 =>
          toOperator (Matrix.single i j (1 : ℂ)))).map (pauliMap lx ly lz)).map
            cstarToOperator.symm) * W) 0 0 0 0 =
        ((![1 + lx + ly + lz, 1 + lx - ly - lz, 1 - lx + ly - lz,
          1 - lx - ly + lz] k : ℝ) : ℂ) := by
      clear hChoi hChoiMat hdiag
      simp only [CStarMatrix.mul_apply, CStarMatrix.add_apply, CStarMatrix.star_apply,
        CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        Fin.sum_univ_two, cstarToOperator_symm_apply, toOperator_symm_pauliMap_single]
      fin_cases k <;> simp [W, e00, e10, Matrix.single] <;> ring
    rw [heval] at hdiag
    exact Complex.zero_le_real.mp hdiag
  exact ⟨hkey 0, hkey 1, hkey 2, hkey 3⟩

/-- A qubit Pauli map is completely positive on `𝓑(Qubit)` if and only if its three real Pauli
eigenvalues satisfy `IsFujiwaraAlgoetTetrahedron`. -/
lemma pauliMap_isCompletelyPositive_iff (lx ly lz : ℝ) :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) 𝓑(Qubit)),
      0 ≤ M → 0 ≤ M.map (pauliMap lx ly lz)) ↔
      IsFujiwaraAlgoetTetrahedron lx ly lz := by
  constructor
  · intro hCP
    exact pauliMap_isFujiwaraAlgoetTetrahedron_of_choi_nonneg lx ly lz
      (hCP 2 _ (cstarMatrix_toOperator_single_nonneg (d := Fin 2)))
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

## D. Qubit Pauli quantum channels

-/

/-- The qubit Pauli channel bundled as a `QuantumChannel Qubit Qubit`. -/
def pauliChannel (lx ly lz : ℝ) (h : IsFujiwaraAlgoetTetrahedron lx ly lz) :
    QuantumChannel Qubit Qubit :=
  Channel.completelyPositiveEquiv.symm
    ⟨{ toLinearMap := pauliMap lx ly lz
       map_cstarMatrix_nonneg' :=
         (pauliMap_isCompletelyPositive_iff lx ly lz).mpr h },
      pauliMap_one lx ly lz⟩

/-- Extending a qubit Pauli quantum channel back to all bounded operators on `Qubit` recovers its
Pauli map. -/
@[simp]
lemma pauliChannel_extend_apply (lx ly lz : ℝ) (h : IsFujiwaraAlgoetTetrahedron lx ly lz)
    (A : 𝓑(Qubit)) :
    (pauliChannel lx ly lz h).1.extend A = pauliMap lx ly lz A := by
  have heq := congrArg Subtype.val
    (Channel.completelyPositiveEquiv.apply_symm_apply
      ⟨{ toLinearMap := pauliMap lx ly lz
         map_cstarMatrix_nonneg' :=
           (pauliMap_isCompletelyPositive_iff lx ly lz).mpr h },
        pauliMap_one lx ly lz⟩)
  exact DFunLike.congr_fun heq A

/-- The qubit Pauli channel with parameters `(1, 1, 1)` is the identity channel on `Qubit`. -/
lemma pauliChannel_id :
    (pauliChannel 1 1 1 IsFujiwaraAlgoetTetrahedron.one).1 =
      Channel.id (quantum Qubit) := by
  apply Channel.ext
  intro A
  apply Subtype.ext
  rw [Channel.id_apply, ← Channel.extend_apply, pauliChannel_extend_apply, pauliMap_id,
    LinearMap.id_apply]

/-- Composing two qubit Pauli quantum channels multiplies their Pauli parameters componentwise. -/
lemma pauliChannel_comp {lx₁ ly₁ lz₁ lx₂ ly₂ lz₂ : ℝ}
    (h₁ : IsFujiwaraAlgoetTetrahedron lx₁ ly₁ lz₁)
    (h₂ : IsFujiwaraAlgoetTetrahedron lx₂ ly₂ lz₂) :
    (pauliChannel lx₁ ly₁ lz₁ h₁).1.comp (pauliChannel lx₂ ly₂ lz₂ h₂).1 =
      (pauliChannel (lx₁ * lx₂) (ly₁ * ly₂) (lz₁ * lz₂) (h₁.mul h₂)).1 := by
  apply Channel.ext
  intro A
  apply Subtype.ext
  rw [Channel.comp_apply, ← Channel.extend_apply, ← Channel.extend_apply, ← Channel.extend_apply,
    pauliChannel_extend_apply, pauliChannel_extend_apply, pauliChannel_extend_apply]
  exact DFunLike.congr_fun (pauliMap_comp lx₁ ly₁ lz₁ lx₂ ly₂ lz₂) (A : 𝓑(Qubit))

end

end QuantumMechanics.Qubit
