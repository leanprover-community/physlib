/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Physlib.Thermodynamics.SimpleSystems.CompositeState
public import Mathlib.Data.Fintype.Basic

/-!
# Thermodynamic walls and constraints

Wall restrictions on collections of subsystems, expressed as constraints between
initial and final composite states.

## i. Overview

We consider the initial and final states of a composite system, with each
subsystem internally in equilibrium in both composite states. The walls of
a composite system specify which individual subsystem coordinates or sums of
subsystem coordinates must retain their initial values in the final state.
For a collection of subsystems bounded by walls, the total internal energy
is the sum of the subsystem internal energies, the total volume is the sum
of their volumes, and the total mole number of each chemical component is
the sum of that component's mole numbers in those subsystems.

`Wall r` records separately whether the total internal energy, the total
volume, and the total mole number of each of the `r` chemical components
must be held fixed. The function `walls` assigns wall restrictions to each
collection of subsystems. A collection may contain a single subsystem,
several subsystems, or all subsystems of the composite system.

`Constraints walls state_0 state_F` states that whenever `walls` requires
a thermodynamic coordinate to be held fixed for a collection of subsystems,
the sum of the values of that coordinate in those subsystems must be the
same in the initial composite state `state_0` and the final composite
state `state_F`.

## ii. Key results

* `Wall r` records which quantities must be held fixed for a collection
  of subsystems.
* `isolatingOutermostWalls` specifies wall restrictions that, when used
  with `Constraints`, fix the total internal energy, total volume, and
  total mole number of each chemical component only for the whole
  composite system.
* `Constraints` expresses the equalities between initial and final totals
  for each collection of subsystems, as required by `walls`.

## iii. Table of contents

- A. Walls
- B. Constraints

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985.

* Section 1.6, pp. 15–16: restrictive and nonrestrictive walls. [ref: callen1985]
* Section 1.7, p. 17: restrictions on internal energy, volume, and mole numbers. [ref: callen1985]
* Section 1.9, p. 26: composite systems, closed systems, and internal constraints. [ref: callen1985]
-/

@[expose] public section

namespace Thermodynamics

/-!
## A. Walls
-/

/-- A wall specification of type `Wall r` records separately whether the
total internal energy, total volume, and total mole number of each of the
`r` chemical components must be held fixed. -/
structure Wall (r : ℕ) where
  /-- Whether the total internal energy is required to be held fixed. -/
  restrictsEnergy : Prop
  /-- Whether the total volume is required to be held fixed. -/
  restrictsVolume : Prop
  /-- For each chemical component, whether its total mole number is
  required to be held fixed. -/
  restrictsMoleNumber : Fin r → Prop

/-- `isolatingOutermostWalls` specifies wall restrictions that, when used
with `Constraints`, fix the total internal energy, total volume, and
total mole number of each chemical component only for the whole
composite system. -/
def isolatingOutermostWalls {r n : ℕ}
    (subsystems : Finset (Fin n)) : Wall r where
  restrictsEnergy := subsystems = Finset.univ
  restrictsVolume := subsystems = Finset.univ
  restrictsMoleNumber := fun _ => subsystems = Finset.univ

open scoped BigOperators

/-!
## B. Constraints
-/

/-- Specifies that whenever `walls` requires a quantity to be held fixed
for a collection of subsystems, its total for that collection is the same
in the initial composite state `state_0` and the final composite state
`state_F`. The quantities considered are internal energy, volume, and
the mole number of each chemical component.

Here `n` is the number of subsystems and `r` is the number of chemical
components. The function `walls` specifies a `Wall r` for each finite
collection of subsystems. Admissibility of the states is imposed separately.

Each implication `→` requires equal initial and final totals when the
wall condition on its left is true. If that condition is false, that
implication imposes no equality.

When `subsystems = Finset.univ`, all `n` subsystems are included.
`Constraints` then applies the restrictions specified by `walls Finset.univ`
to the initial and final totals of the whole composite system. -/
def Constraints {r n : ℕ}
    (walls : Finset (Fin n) → Wall r)
    (state_0 state_F : CompositeState r n) : Prop :=
  /- For every collection of subsystems, if `walls` requires its total
     internal energy to be held fixed, the sum of their final internal
     energies must equal the sum of their initial internal energies.
     The same applies to volume and to each chemical component's mole
     number whenever `walls` requires that total to be held fixed. -/
  ∀ subsystems,
    ((walls subsystems).restrictsEnergy →
      (∑ i ∈ subsystems, (state_F i).U) =
        ∑ i ∈ subsystems, (state_0 i).U) ∧
    ((walls subsystems).restrictsVolume →
      (∑ i ∈ subsystems, (state_F i).V) =
        ∑ i ∈ subsystems, (state_0 i).V) ∧
    (∀ j, (walls subsystems).restrictsMoleNumber j →
      (∑ i ∈ subsystems, (state_F i).N j) =
        ∑ i ∈ subsystems, (state_0 i).N j)

end Thermodynamics
