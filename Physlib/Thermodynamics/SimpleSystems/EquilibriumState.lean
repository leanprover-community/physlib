/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Thermodynamic equilibrium states

Equilibrium states of simple systems represented by thermodynamic coordinates.

## i. Overview

Macroscopic systems often retain a memory of their recent history. For example, a fluid
continues to swirl after stirring stops. Eventually, however, the currents die away and
the fluid loses this memory, settling into a time-independent state, that is, an
equilibrium state. Equilibrium thermodynamics describes such states.

When we probe these equilibrium states macroscopically, we observe only those properties
that survive averaging over many atomic periods and interatomic distances. The internal
energy `U` survives this averaging because the energy of an isolated system remains
constant even as its microscopic motions change. The volume `V` survives this averaging
because an overall expansion or contraction remains observable on macroscopic scales.
The mole numbers specify the system’s chemical composition, with `N i` giving the total
amount of component `i` regardless of how its molecules are distributed within the system.

Together, these quantities specify the equilibrium state of a simple macroscopic system
and thus serve as its thermodynamic coordinates. This file focuses on simple systems whose
mechanical and electrical properties can be described without additional state variables such
as elastic strain or an electric dipole moment. We represent the equilibrium state of such a
system by a tuple `(U, V, N)` of type `EquilibriumState r`, where `U` and `V` are real numbers
and `N : Fin r → ℝ` assigns a mole number to each of the `r` chemical components.
A value `c : ThermodynamicCoordinate r` selects one of these coordinates,
and `state.coordinate c` gives its value in `state`.

In later files, the admissible domain for a given model is represented as the set of states
of type `EquilibriumState r` that satisfy the model’s physical restrictions. The two examples
below show how to define an admissible domain for an ideal gas and one for a van der Waals gas,
each of type `Set (EquilibriumState 1)`.

For a one-component ideal gas, an admissible domain (here of type
`Set (EquilibriumState 1)`) is the set of states with positive internal energy,
volume, and mole number.

```lean
example : Set (EquilibriumState 1) :=
  {state | 0 < state.U ∧ 0 < state.V ∧ 0 < state.N 0}
```

For a one-component van der Waals gas with model parameters `a` and `b`, the
admissible domain used in the entropy formula (here of type `Set (EquilibriumState 1)`)
is the set of states with positive mole number, volume per mole `v` satisfying
`0 < v` and `0 < v - b`, and internal energy per mole `u` satisfying `0 < u + a / v`.

```lean
example (a b : ℝ) : Set (EquilibriumState 1) :=
  {state |
    let n := state.N 0
    let v := state.V / n
    let u := state.U / n
    0 < n ∧ 0 < v ∧ 0 < v - b ∧ 0 < u + a / v}
```

When `b > 0`, any `state` with `0 < state.U`, `0 < state.N 0`, and `v = b` belongs
to the ideal-gas domain above, but the van der Waals domain excludes it because
it requires `v > b`.

## ii. Key results

* `EquilibriumState r` is the type `ℝ × ℝ × (Fin r → ℝ)` of tuples `(U, V, N)` representing
  equilibrium states of a simple system with `r` chemical components.
* `EquilibriumState.U` and `EquilibriumState.V` return the internal energy and volume of a
  state. `EquilibriumState.N` returns the function assigning a mole number to each component,
  so `state.N j` is the mole number of component `j`.
* `ThermodynamicCoordinate r` has constructors `.energy`, `.volume`, and
  `.moles i`. The accessor `EquilibriumState.coordinate` gives the value
  of the selected coordinate in a state and is written `state.coordinate c`.

## iii. Table of contents

- A. Equilibrium states

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985.

* Section 1.5, p. 13: specification of equilibrium states by internal energy,
  volume, and component mole numbers. [ref: callen1985]
-/

@[expose] public section

namespace Thermodynamics

/-!
## A. Equilibrium states
-/

/-- An equilibrium state of a simple system with `r` chemical components is represented
by a tuple `(U, V, N)` of thermodynamic coordinates, where `U` is the internal energy,
`V` is the volume, and `N i` is the mole number of component `i`. In later files, each
model specifies its admissible domain as a set of these tuples. -/
abbrev EquilibriumState (r : ℕ) : Type :=
  ℝ × ℝ × (Fin r → ℝ)

namespace EquilibriumState

/-- `state.U` is the internal energy of the equilibrium state `state`. -/
abbrev U {r : ℕ} (state : EquilibriumState r) : ℝ :=
  state.1

/-- `state.V` is the volume of the equilibrium state `state`. -/
abbrev V {r : ℕ} (state : EquilibriumState r) : ℝ :=
  state.2.1

/-- `state.N i` is the mole number of chemical component `i` in the equilibrium state `state`. -/
abbrev N {r : ℕ} (state : EquilibriumState r) : Fin r → ℝ :=
  state.2.2

end EquilibriumState

/-- A value `c : ThermodynamicCoordinate r` selects a coordinate of an
equilibrium state of a simple system with `r` chemical components. -/
inductive ThermodynamicCoordinate (r : ℕ) : Type where
  /-- `.energy` selects the internal energy `U`. -/
  | energy
  /-- `.volume` selects the volume `V`. -/
  | volume
  /-- `.moles i` selects the mole number `N i` of chemical component `i`. -/
  | moles (i : Fin r)

/-- `state.coordinate c` gives the value of the selected coordinate `c`
in the equilibrium state `state`. -/
def EquilibriumState.coordinate {r : ℕ} (state : EquilibriumState r) : ThermodynamicCoordinate r → ℝ
  | .energy => state.U
  | .volume => state.V
  | .moles i => state.N i

end Thermodynamics
