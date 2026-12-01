/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.FiniteTarget.Operators
public import Physlib.Relativity.PauliMatrices.Basic

/-!

# The Pauli gates

## i. Overview

The Pauli gates as bounded operators on `Qubit`. `Qubit.pauli μ` for `μ : Fin 4` is the image of
the Pauli matrix `PauliMatrix.pauliMatrix` under `FiniteHilbertSpace.toOperator`, with `pauli 0`
the identity and `pauli 1`, `pauli 2`, `pauli 3` the gates `X`, `Y`, `Z`. The relations between
the gates are transferred from the Pauli matrices.

## ii. Key results

- `Qubit.pauli` : the Pauli gates, indexed by `Fin 4`.
- `Qubit.pauli_mul_self` : each Pauli gate squares to the identity.
- `Qubit.pauli_two_mul_pauli_one` and the other anticommutators of `X`, `Y`, `Z`.
- `Qubit.isSelfAdjoint_pauli`, `Qubit.pauli_mem_unitary` : the Pauli gates are self-adjoint
  and unitary.

## iii. Table of contents

- A. The Pauli gates
- B. Products of Pauli gates
- C. Self-adjointness and unitarity

## iv. References

* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Section 4.2.

-/

@[expose] public section

namespace QuantumMechanics

namespace Qubit

open FiniteHilbertSpace Complex PauliMatrix

/-!

## A. The Pauli gates

-/

/-- The Pauli gates on a qubit: `pauli 0` is the identity and `pauli 1`, `pauli 2`, `pauli 3` are
the gates `X`, `Y`, `Z`. -/
noncomputable def pauli (μ : Fin 4) : 𝓑(Qubit) := toOperator (σ (finSumFinEquiv.symm μ))

lemma pauli_zero : pauli 0 = 1 := by
  rw [← map_one toOperator]
  rfl

lemma pauli_one : pauli 1 = toOperator !![0, 1; 1, 0] := rfl

lemma pauli_two : pauli 2 = toOperator !![0, -I; I, 0] := rfl

lemma pauli_three : pauli 3 = toOperator !![1, 0; 0, -1] := rfl

/-!

## B. Products of Pauli gates

-/

@[simp]
lemma pauli_mul_self (μ : Fin 4) : pauli μ * pauli μ = 1 := by
  simp [pauli, ← map_mul]

lemma pauli_two_mul_pauli_one : pauli 2 * pauli 1 = -(pauli 1 * pauli 2) := by
  simp only [pauli, ← map_mul, ← map_neg]
  exact congrArg toOperator σ2_mul_σ1

lemma pauli_three_mul_pauli_one : pauli 3 * pauli 1 = -(pauli 1 * pauli 3) := by
  simp only [pauli, ← map_mul, ← map_neg]
  exact congrArg toOperator σ3_mul_σ1

lemma pauli_three_mul_pauli_two : pauli 3 * pauli 2 = -(pauli 2 * pauli 3) := by
  simp only [pauli, ← map_mul, ← map_neg]
  exact congrArg toOperator σ3_mul_σ2

/-!

## C. Self-adjointness and unitarity

-/

lemma isSelfAdjoint_pauli (μ : Fin 4) : IsSelfAdjoint (pauli μ) :=
  IsSelfAdjoint.map toOperator (pauliMatrix_selfAdjoint _)

lemma pauli_mem_unitary (μ : Fin 4) : pauli μ ∈ unitary 𝓑(Qubit) := by
  simp [Unitary.mem_iff, (isSelfAdjoint_pauli μ).star_eq]

end Qubit

end QuantumMechanics
