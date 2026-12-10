/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# Constant-time slices of spacetime

The event at a given time and place, and the chain rule relating the spatial derivative of a field
on `Space 3` to its chart derivative `∂_` on spacetime.

## i. Overview

A static field on spacetime is a function of space alone, and its spatial derivatives are the
spatial coordinates on a constant-time slice. This module records the map taking a point of space to
the event at a fixed time and place, `spatialSliceEmbedding c t`, and proves that differentiating a
field on spacetime along that slice is its chart derivative `∂_ (Sum.inr k)`, the chain rule
`spaceDeriv_comp_spatialSliceEmbedding`. The slice map is used to compare the chart Laplacian with
Physlib's `Space.laplacian`, and to state the weak-field limit in terms of fields on spacetime.

## ii. Key results

- `spatialSliceEmbedding` : the event at time `t` at a point of space.
- `spatialSliceLinearMap` : the linear part of the slice, with
  `spatialSliceLinearMap_basis` identifying it on the spatial basis.
- `spatialSliceEmbedding_time_space` : the slice through the coordinates of an event is that
  event.
- `spaceDeriv_comp_spatialSliceEmbedding` : the chain rule along a constant-time slice.

## iii. Table of contents

- A. The constant-time slice

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

open scoped SpaceTime

namespace SpaceTime

/-!

## A. The constant-time slice

The time-and-space coordinates of an event split spacetime into a time and a point of space; fixing
the time leaves a copy of space inside spacetime, and derivatives along it are the spatial
derivatives of a static field.

-/

/-- The event at time `t` at the point `s` of space. -/
noncomputable def spatialSliceEmbedding (c : SpeedOfLight) (t : Time) :
    Space 3 → SpaceTime 3 :=
  fun s => (SpaceTime.toTimeAndSpace c).symm (t, s)

/-- The linear part of the slice map: the displacement of the event from the origin `(t, 0)` of the
slice. -/
noncomputable def spatialSliceLinearMap (c : SpeedOfLight) : Space 3 →L[ℝ] SpaceTime 3 :=
  (SpaceTime.toTimeAndSpace c).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ Time (Space 3)

/-- The slice map is its origin plus its linear part. -/
lemma spatialSliceEmbedding_eq_add (c : SpeedOfLight) (t : Time) (s : Space 3) :
    spatialSliceEmbedding c t s =
      (SpaceTime.toTimeAndSpace c).symm (t, 0) + spatialSliceLinearMap c s := by
  have hL : spatialSliceLinearMap c s = (SpaceTime.toTimeAndSpace c).symm (0, s) := by
    simp [spatialSliceLinearMap]
  rw [spatialSliceEmbedding, hL, ← map_add]
  congr 1
  ext <;> simp

/-- The slice through the time and space coordinates of an event passes through that event. -/
lemma spatialSliceEmbedding_time_space (c : SpeedOfLight) (x : SpaceTime 3) :
    spatialSliceEmbedding c (SpaceTime.time c x) (SpaceTime.space x) = x := by
  have hpair : (SpaceTime.time c x, SpaceTime.space x) = SpaceTime.toTimeAndSpace c x := by
    simp [SpaceTime.toTimeAndSpace]
  rw [spatialSliceEmbedding, hpair]
  exact (SpaceTime.toTimeAndSpace c).symm_apply_apply x

/-- On the spatial basis, the linear part of the slice is the spatial basis of spacetime. -/
lemma spatialSliceLinearMap_basis (c : SpeedOfLight) (k : Fin 3) :
    spatialSliceLinearMap c (Space.basis k) = Lorentz.Vector.basis (Sum.inr k) := by
  have h := congrArg (SpaceTime.toTimeAndSpace c).symm
    (SpaceTime.toTimeAndSpace_basis_inr (c := c) k)
  simpa [spatialSliceLinearMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    using h.symm

/-- Differentiating a field on spacetime along a constant-time slice is its chart derivative in
the corresponding spatial direction. -/
lemma spaceDeriv_comp_spatialSliceEmbedding (c : SpeedOfLight) (Φ : SpaceTime 3 → ℝ)
    (t : Time) (s : Space 3) (k : Fin 3)
    (hΦ : DifferentiableAt ℝ Φ (spatialSliceEmbedding c t s)) :
    Space.deriv k (fun u => Φ (spatialSliceEmbedding c t u)) s =
      ∂_ (Sum.inr k) Φ (spatialSliceEmbedding c t s) := by
  let x₀ : SpaceTime 3 := (SpaceTime.toTimeAndSpace c).symm (t, 0)
  have hfun : (fun u : Space 3 => Φ (spatialSliceEmbedding c t u)) =
      fun u => Φ (x₀ + spatialSliceLinearMap c u) :=
    funext fun u => congrArg Φ (spatialSliceEmbedding_eq_add c t u)
  have hlin : HasFDerivAt (fun u : Space 3 => x₀ + spatialSliceLinearMap c u)
      (0 + spatialSliceLinearMap c) s :=
    (hasFDerivAt_const x₀ s).add (spatialSliceLinearMap c).hasFDerivAt
  have hΦ' : DifferentiableAt ℝ Φ (x₀ + spatialSliceLinearMap c s) :=
    spatialSliceEmbedding_eq_add c t s ▸ hΦ
  have hcomp := hΦ'.hasFDerivAt.comp s hlin
  simp only [Function.comp_def] at hcomp
  rw [hfun, Space.deriv_eq_fderiv_basis, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    add_apply, zero_apply, zero_add, spatialSliceLinearMap_basis,
    ← spatialSliceEmbedding_eq_add c t s, ← SpaceTime.deriv_eq]

end SpaceTime
