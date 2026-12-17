/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
/-!

# The Hamiltonian of a Hilbert space

## i. Overview

A Hamiltonian operator on a quantum Hilbert space `HS` is a self-adjoint, possibly unbounded
operator `HS →ₗ.[ℂ] HS`. The class `HamiltonianOp HS` records a canonical choice of such an
operator on the type `HS`.

Being a class on the type, it provides at most one Hamiltonian per type. Different systems on the
same underlying space are separated by a type synonym, see `WithHamiltonian`. A type without a
canonical Hamiltonian, such as `Qubit`, has no instance.

## ii. Key results

- `HamiltonianOp` : the class of a canonical self-adjoint Hamiltonian operator on a Hilbert space.

## iii. Table of contents

- A. The class `HamiltonianOp`

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics

open LinearPMap

/-!
## A. The class `HamiltonianOp`
-/

/-- A canonical self-adjoint Hamiltonian operator on the Hilbert space `HS`. -/
class HamiltonianOp (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℂ HS]
    [CompleteSpace HS] where
  /-- The self-adjoint Hamiltonian operator. -/
  hamiltonian : HS →ₗ.[ℂ] HS
  /-- The Hamiltonian operator is self-adjoint. -/
  isSelfAdjoint_hamiltonian : IsSelfAdjoint hamiltonian

namespace HamiltonianOp

@[inherit_doc hamiltonian]
scoped notation "ℋ" => HamiltonianOp.hamiltonian

end HamiltonianOp

end QuantumMechanics

end
