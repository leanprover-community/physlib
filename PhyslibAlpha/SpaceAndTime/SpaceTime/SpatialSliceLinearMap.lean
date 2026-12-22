/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Nat.Choose.Multinomial
public import Physlib.SpaceAndTime.SpaceTime.Basic

/-!

# The linear part of a constant-time slice

The displacement of a point of space inside its constant-time slice of spacetime.

## i. Overview

The event at time `t` and place `s` is the origin `(t, 0)` of its slice plus a displacement that
depends on `s` alone, `spatialSliceLinearMap c s`. That displacement is the linear part of the
slice: a continuous linear map, whose value on the basis of space is the matching spatial basis of
spacetime. This is what makes differentiating along a slice a chart derivative in a spatial
direction, in `spaceDeriv_comp_spatialSliceEmbedding`.

## ii. Key results

- `spatialSliceLinearMap` : the linear part of the constant-time slice.
- `spatialSliceLinearMap_basis` : on the spatial basis it is the spatial basis of spacetime.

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

Fixing the time leaves a copy of space inside spacetime, and moving within that copy is an affine
map from space to spacetime. Its linear part is continuous and linear, and that linear part is the
object of this module.

-/

/-- The linear part of the slice map: the displacement of the event from the origin `(t, 0)` of the
slice. -/
noncomputable def spatialSliceLinearMap (c : SpeedOfLight) : Space 3 →L[ℝ] SpaceTime 3 :=
  (SpaceTime.toTimeAndSpace c).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ Time (Space 3)

/-- On the spatial basis, the linear part of the slice is the spatial basis of spacetime. -/
lemma spatialSliceLinearMap_basis (c : SpeedOfLight) (k : Fin 3) :
    spatialSliceLinearMap c (Space.basis k) = Lorentz.Vector.basis (Sum.inr k) := by
  have h := congrArg (SpaceTime.toTimeAndSpace c).symm
    (SpaceTime.toTimeAndSpace_basis_inr (c := c) k)
  simpa [spatialSliceLinearMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    using h.symm

end SpaceTime
