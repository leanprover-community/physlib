/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Hyperboloidal.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Point
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Basic

/-!

# Shared chart points

The common point constructor and projection lemmas of the metric chart transitions.

## i. Overview

The charts all carry their time in slot `0`, the radial coordinate in slot `1` and the angular
coordinate in slot `2`, so one point constructor serves every conversion. The coordinate
projections of each chart are recorded at this point.

## ii. Key results

- `Metrics.Transitions.pointAt` : the chart point constructor with time zero.
- `Metrics.Transitions.pointAt_eq_pointAt` : two chart points are equal exactly when their
  spatial coordinates are equal.

## iii. Table of contents

- A. Chart points

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

open SpaceTime

/-!

## A. Chart points

The charts all carry their time in slot `0`, the radial coordinate in slot `1` and the angular
coordinate in slot `2`, so one point constructor serves every conversion.

-/

/-- The chart point with time zero and spatial coordinates `(u, v, 0)` in slots `1`, `2`, `3`. -/
def pointAt (u v : ℝ) : SpaceTime 3 :=
  Spherical.pointAt u v

/-- The radial coordinate of the spherical chart reads the first spatial coordinate. -/
@[simp]
lemma spherical_radius_pointAt (u v : ℝ) : Spherical.radius (pointAt u v) = u := by
  simp [pointAt]

/-- The polar angle of the spherical chart reads the second spatial coordinate. -/
@[simp]
lemma spherical_polar_pointAt (u v : ℝ) : Spherical.polar (pointAt u v) = v := by
  simp [pointAt]

/-- The radial coordinate of the spheroidal chart reads the first spatial coordinate. -/
@[simp]
lemma spheroidal_radialCoord_pointAt (u v : ℝ) :
    Spheroidal.SpheroidalMetric.radialCoord (pointAt u v) = u := by
  simp [Spheroidal.SpheroidalMetric.radialCoord, pointAt, Spherical.pointAt]

/-- The angular coordinate of the spheroidal chart reads the second spatial coordinate. -/
@[simp]
lemma spheroidal_polarAngle_pointAt (u v : ℝ) :
    Spheroidal.SpheroidalMetric.polarAngle (pointAt u v) = v := by
  simp [Spheroidal.SpheroidalMetric.polarAngle, pointAt, Spherical.pointAt]

/-- The radial coordinate of the paraboloidal chart reads the first spatial coordinate. -/
@[simp]
lemma paraboloidal_radialCoord_pointAt (u v : ℝ) :
    Paraboloidal.ParaboloidalMetric.radialCoord (pointAt u v) = u := by
  simp [Paraboloidal.ParaboloidalMetric.radialCoord, pointAt, Spherical.pointAt]

/-- The second coordinate of the paraboloidal chart reads the second spatial coordinate. -/
@[simp]
lemma paraboloidal_polarAngle_pointAt (u v : ℝ) :
    Paraboloidal.ParaboloidalMetric.polarAngle (pointAt u v) = v := by
  simp [Paraboloidal.ParaboloidalMetric.polarAngle, pointAt, Spherical.pointAt]

/-- The radial coordinate of the hyperboloidal chart reads the first spatial coordinate. -/
@[simp]
lemma hyperboloidal_radialCoord_pointAt (u v : ℝ) :
    Hyperboloidal.HyperboloidalMetric.radialCoord (pointAt u v) = u := by
  simp [Hyperboloidal.HyperboloidalMetric.radialCoord, pointAt, Spherical.pointAt]

/-- The angular coordinate of the hyperboloidal chart reads the second spatial coordinate. -/
@[simp]
lemma hyperboloidal_polarAngle_pointAt (u v : ℝ) :
    Hyperboloidal.HyperboloidalMetric.polarAngle (pointAt u v) = v := by
  simp [Hyperboloidal.HyperboloidalMetric.polarAngle, pointAt, Spherical.pointAt]

/-- The radial coordinate of the toroidal chart reads the first spatial coordinate. -/
@[simp]
lemma toroidal_xiCoord_pointAt (u v : ℝ) :
    Toroidal.ToroidalMetric.xiCoord (pointAt u v) = u := by
  simp [Toroidal.ToroidalMetric.xiCoord, pointAt, Spherical.pointAt]

/-- The angular coordinate of the toroidal chart reads the second spatial coordinate. -/
@[simp]
lemma toroidal_etaCoord_pointAt (u v : ℝ) :
    Toroidal.ToroidalMetric.etaCoord (pointAt u v) = v := by
  simp [Toroidal.ToroidalMetric.etaCoord, pointAt, Spherical.pointAt]

/-- Two chart points with the same spatial coordinates are equal. -/
@[simp]
lemma pointAt_eq_pointAt {u v u' v' : ℝ} :
    pointAt u v = pointAt u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    constructor
    · simpa [pointAt, Spherical.pointAt] using
        congrArg (fun x : SpaceTime 3 => x (Sum.inr 0)) h
    · simpa [pointAt, Spherical.pointAt] using
        congrArg (fun x : SpaceTime 3 => x (Sum.inr 1)) h
  · rintro ⟨rfl, rfl⟩
    rfl

end Transitions

end Metrics

end GeneralRelativity
