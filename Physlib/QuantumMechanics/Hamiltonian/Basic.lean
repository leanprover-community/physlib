/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint

/-!

# The Hamiltonian of a quantum Hilbert space

## i. Overview

A Hamiltonian on a quantum Hilbert space `HS` is a self-adjoint, possibly unbounded
operator `HS →ₗ.[ℂ] HS`. The structure `Hamiltonian HS` bundles such an operator with a proof of
self-adjointness. It is a structure on the Hilbert space and not a class on the type, so several
Hamiltonians, for example those of a free particle and of hydrogen, can live on the same space.
A Hilbert space without a canonical Hamiltonian, such as `QubitSpace`, needs no special treatment.

## ii. Key results

- `Hamiltonian` : a self-adjoint operator on a quantum Hilbert space.

## iii. Table of contents

- A. The structure `Hamiltonian`

## iv. References

* None.

-/

@[expose] public section
noncomputable section

namespace QuantumMechanics

open LinearPMap

variable? (HS : Type*) [QuantumHilbertSpace HS] =>
  (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℂ HS] [CompleteSpace HS]

/-!

## A. The structure `Hamiltonian`

-/

/-- A Hamiltonian on the quantum Hilbert space `HS`: a self-adjoint operator `HS →ₗ.[ℂ] HS`. -/
structure Hamiltonian where
  /-- The underlying, possibly unbounded, operator. -/
  op : HS →ₗ.[ℂ] HS
  /-- The operator is self-adjoint. -/
  isSelfAdjoint_op : IsSelfAdjoint op

end QuantumMechanics
