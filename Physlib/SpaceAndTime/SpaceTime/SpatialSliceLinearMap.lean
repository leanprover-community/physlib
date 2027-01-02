/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic

/-!

# The linear part of a constant-time slice

The displacement of a point of space inside its constant-time slice of spacetime.

## i. Overview

An event at a given time and spatial position is the spatial origin of its constant-time slice
plus a purely spatial displacement. That displacement defines a continuous linear embedding
`spatialSliceLinearMap` from `Space d` into `SpaceTime d`, mapping each spatial basis vector to
the matching spatial basis vector of spacetime. This allows differentiating along a constant-time
slice to be expressed as a spatial partial derivative on spacetime.

## ii. Key results

- `spatialSliceLinearMap` : the continuous linear embedding of space into a constant-time slice of
  spacetime.
- `spatialSliceLinearMap_apply` : evaluation of the embedding via `toTimeAndSpace`.
- `spatialSliceLinearMap_basis` : the embedding maps each spatial basis vector to the corresponding
  spatial basis vector of spacetime.

## iii. Table of contents

- A. The linear part of the slice

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

open scoped SpaceTime

namespace SpaceTime

/-!

## A. The linear part of the slice

Fixing time embeds space as a constant-time slice of spacetime; this section defines the
continuous linear part of that embedding and evaluates it on the spatial basis.

-/

/-- The continuous linear embedding of `d`-dimensional space into a constant-time slice of
spacetime, giving the spatial displacement of an event from the spatial origin of its slice. -/
noncomputable def spatialSliceLinearMap {d : ℕ} (c : SpeedOfLight := 1) :
    Space d →L[ℝ] SpaceTime d :=
  (SpaceTime.toTimeAndSpace c).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ Time (Space d)

@[simp]
lemma spatialSliceLinearMap_apply {d : ℕ} (c : SpeedOfLight) (s : Space d) :
    spatialSliceLinearMap c s = (SpaceTime.toTimeAndSpace c).symm (0, s) := rfl

/-- The linear embedding of space into a constant-time slice maps each spatial basis vector to the
corresponding spatial basis vector of spacetime. -/
lemma spatialSliceLinearMap_basis {d : ℕ} (c : SpeedOfLight) (k : Fin d) :
    spatialSliceLinearMap c (Space.basis k) = Lorentz.Vector.basis (Sum.inr k) := by
  rw [spatialSliceLinearMap_apply, ← SpaceTime.toTimeAndSpace_basis_inr (c := c) k,
    ContinuousLinearEquiv.symm_apply_apply]

end SpaceTime
