/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import Physlib.Thermodynamics.SimpleSystems.EquilibriumState

/-!
# Thermodynamic composite states

Composite states with one equilibrium state per subsystem.

## i. Overview

The type `CompositeState r n` represents a composite state as a function assigning an
`EquilibriumState r` to each of `n` subsystems. Each subsystem is understood to be internally
in equilibrium, but the subsystems need not be in equilibrium with one another.

## ii. Key results

* `CompositeState r n` is the function type `Fin n → EquilibriumState r`. A composite state
  assigns an equilibrium state to each of the `n` subsystems. Mutual equilibrium among the
  subsystems is not required.

## iii. Table of contents

- A. Composite states

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985.

* Section 1.9, p. 26: composite systems consisting of simple subsystems. [ref: callen1985]
-/

@[expose] public section

namespace Thermodynamics

/-!
## A. Composite states
-/

/-- A composite state of type `CompositeState r n` assigns an equilibrium state of type
`EquilibriumState r` to each subsystem `i : Fin n`. All subsystems share the same
component index type `Fin r`. Each subsystem is internally in equilibrium, but the
subsystems need not be in equilibrium with one another. -/
abbrev CompositeState (r n : ℕ) : Type :=
  Fin n → EquilibriumState r

end Thermodynamics
