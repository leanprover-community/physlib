/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!

# The Hadamard gate

## i. Overview

The Hadamard gate as a bounded operator on `Qubit`, the image of its matrix in the standard basis
under `FiniteHilbertSpace.toOperator`. It squares to the identity, exchanges the Pauli gates
`X` and `Z` under conjugation, and is self-adjoint and unitary.

## ii. Key results

- `Qubit.hadamard` : the Hadamard gate.
- `Qubit.hadamard_mul_self` : `H² = 1`.
- `Qubit.hadamard_mul_pauli_one`, `Qubit.hadamard_mul_pauli_three` : `H X = Z H`, `H Z = X H`.
- `Qubit.isSelfAdjoint_hadamard`, `Qubit.hadamard_mem_unitary` : `H` is self-adjoint and
  unitary.

## iii. Table of contents

- A. The Hadamard gate
- B. Products with the Hadamard gate
- C. Self-adjointness and unitarity

## iv. References

* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Section 4.2.

-/

@[expose] public section

namespace QuantumMechanics

namespace Qubit

open FiniteHilbertSpace Complex

/-!

## A. The Hadamard gate

-/

/-- The Hadamard gate. -/
noncomputable def hadamard : 𝓑(Qubit) :=
  toOperator !![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹;
    (Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]

/-!

## B. Products with the Hadamard gate

-/

lemma hadamard_mul_self : hadamard * hadamard = 1 := by
  rw [hadamard, ← map_mul toOperator, ← map_one toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← mul_inv, ← ofReal_mul] <;> norm_num

lemma hadamard_mul_pauli_one : hadamard * pauli 1 = pauli 3 * hadamard := by
  rw [hadamard, pauli_one, pauli_three, ← map_mul toOperator, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma hadamard_mul_pauli_three : hadamard * pauli 3 = pauli 1 * hadamard := by
  rw [hadamard, pauli_three, pauli_one, ← map_mul toOperator, ← map_mul toOperator]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-!

## C. Self-adjointness and unitarity

-/

lemma isSelfAdjoint_hadamard : IsSelfAdjoint hadamard :=
  IsSelfAdjoint.map toOperator
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [← ofReal_inv])

lemma hadamard_mem_unitary : hadamard ∈ unitary 𝓑(Qubit) := by
  rw [Unitary.mem_iff, isSelfAdjoint_hadamard.star_eq]
  exact ⟨hadamard_mul_self, hadamard_mul_self⟩

end Qubit

end QuantumMechanics
