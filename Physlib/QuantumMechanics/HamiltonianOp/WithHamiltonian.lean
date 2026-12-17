/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.HamiltonianOp.Basic
/-!

# A Hilbert space with a chosen Hamiltonian

## i. Overview

Several quantum systems can live on the same Hilbert space, for example a free particle and
hydrogen on `L²` of space. Since `HamiltonianOp` is a class on the type, such systems are separated
by a type synonym, in analogy with `WithLp`.

`WithHamiltonian HS H hH` is `HS` itself, equipped with the canonical Hamiltonian `H` which is
self-adjoint by `hH`.

## ii. Key results

- `WithHamiltonian` : the type synonym `HS` with the canonical Hamiltonian `H`.

## iii. Table of contents

- A. Definition
- B. Instances

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics

open LinearPMap

/-!
## A. Definition
-/

/-- The Hilbert space `HS` carrying the self-adjoint operator `H` as its canonical Hamiltonian. -/
def WithHamiltonian (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℂ HS]
    [CompleteSpace HS] (_H : HS →ₗ.[ℂ] HS) (_hH : IsSelfAdjoint _H) : Type _ := HS

namespace WithHamiltonian

variable {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℂ HS] [CompleteSpace HS]
  {H : HS →ₗ.[ℂ] HS} {hH : IsSelfAdjoint H}

/-!
## B. Instances
-/

instance : NormedAddCommGroup (WithHamiltonian HS H hH) := inferInstanceAs (NormedAddCommGroup HS)

instance : InnerProductSpace ℂ (WithHamiltonian HS H hH) := inferInstanceAs (InnerProductSpace ℂ HS)

instance : CompleteSpace (WithHamiltonian HS H hH) := inferInstanceAs (CompleteSpace HS)

instance : HamiltonianOp (WithHamiltonian HS H hH) := ⟨H, hH⟩

end WithHamiltonian

end QuantumMechanics

end
