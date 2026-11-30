/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!

# The phase gates

## i. Overview

The phase gates `S` and `T` as bounded operators on `Qubit`, the images of their matrices in the
standard basis under `FiniteHilbertSpace.toOperator`. They satisfy `T² = S` and `S² = Z`,
commute with each other and with the Pauli gate `Z`, and are unitary.

## ii. Key results

- `Qubit.phaseS`, `Qubit.phaseT` : the phase gates.
- `Qubit.phaseS_mul_self`, `Qubit.phaseT_mul_self` : `S² = Z`, `T² = S`.
- `Qubit.pauli_three_mul_phaseS` and the other commutation relations.
- `Qubit.phaseS_mem_unitary`, `Qubit.phaseT_mem_unitary` : `S` and `T` are unitary.

## iii. Table of contents

- A. The phase gates
- B. Products of phase gates
- C. Unitarity

## iv. References

* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Section 4.2.

-/

@[expose] public section

namespace QuantumMechanics

namespace Qubit

open FiniteHilbertSpace Complex

/-!

## A. The phase gates

-/

/-- The phase gate `S`. -/
noncomputable def phaseS : 𝓑(Qubit) := toOperator !![1, 0; 0, I]

/-- The phase gate `T`. -/
noncomputable def phaseT : 𝓑(Qubit) := toOperator !![1, 0; 0, exp (Real.pi / 4 * I)]

/-!

## B. Products of phase gates

-/

lemma phaseS_mul_self : phaseS * phaseS = pauli 3 := by
  rw [phaseS, pauli_three, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma phaseT_mul_self : phaseT * phaseT = phaseS := by
  rw [phaseT, phaseS, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ← exp_add]
  rw [show (Real.pi : ℂ) / 4 * I + Real.pi / 4 * I = Real.pi / 2 * I by ring,
    exp_pi_div_two_mul_I]

lemma pauli_three_mul_phaseS : pauli 3 * phaseS = phaseS * pauli 3 := by
  rw [pauli_three, phaseS, ← map_mul toOperator, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma pauli_three_mul_phaseT : pauli 3 * phaseT = phaseT * pauli 3 := by
  rw [pauli_three, phaseT, ← map_mul toOperator, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma phaseS_mul_phaseT : phaseS * phaseT = phaseT * phaseS := by
  rw [phaseS, phaseT, ← map_mul toOperator, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

/-!

## C. Unitarity

-/

lemma phaseS_mem_unitary : phaseS ∈ unitary 𝓑(Qubit) :=
  Unitary.map_mem toOperator (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

lemma phaseT_mem_unitary : phaseT ∈ unitary 𝓑(Qubit) :=
  Unitary.map_mem toOperator (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Complex.mul_conj', Complex.conj_mul', Complex.norm_exp])

end Qubit

end QuantumMechanics
