/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Basic

/-!

# Focal-coordinate chart maps

The shared focal-coordinate maps of the spheroidal and hyperboloidal charts.

## i. Overview

The spheroidal and hyperboloidal charts both identify their radial coordinate with
`arsinh (r / a)` and `a * sinh ξ`. The definitions `sphericalPointOfFocal` and
`focalPointOfSpherical` record this common coordinate map.

## ii. Key results

- `Metrics.Transitions.sphericalPointOfFocal`, `focalPointOfSpherical` : the shared maps between
  spherical and focal coordinates.
- `Metrics.Transitions.spherical_radius_sphericalPointOfFocal`,
  `spherical_polar_sphericalPointOfFocal` : the spherical radius and angle of the focal point.

## iii. Table of contents

- A. Focal-coordinate maps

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

## A. Focal-coordinate maps

The spheroidal and hyperboloidal charts both identify their radial coordinate with
`arsinh (r / a)` and `a * sinh ξ`.

-/

/-- The spherical chart point at radius `a * sinh ξ` and angle `η`. This is the common
coordinate map of the spheroidal and hyperboloidal charts with focal parameter `a`. -/
noncomputable def sphericalPointOfFocal (a ξ η : ℝ) : SpaceTime 3 :=
  pointAt (a * Real.sinh ξ) η

/-- The focal-coordinate point is the chart point at radius `a * sinh ξ` and angle `η`. -/
lemma sphericalPointOfFocal_eq_pointAt (a ξ η : ℝ) :
    sphericalPointOfFocal a ξ η = pointAt (a * Real.sinh ξ) η :=
  rfl

/-- The chart point with focal parameter `a`, spherical radius `r` and polar angle `θ`, in
focal coordinates `ξ = arsinh (r / a)` and `η = θ`. This is the common coordinate map of the
spheroidal and hyperboloidal charts. -/
noncomputable def focalPointOfSpherical (a r θ : ℝ) : SpaceTime 3 :=
  pointAt (Real.arsinh (r / a)) θ

/-- The spherical point with focal parameter `a` is the chart point at focal coordinates
`(arsinh (r / a), θ)`. -/
lemma focalPointOfSpherical_eq_pointAt (a r θ : ℝ) :
    focalPointOfSpherical a r θ = pointAt (Real.arsinh (r / a)) θ :=
  rfl

/-- The spherical radius of `sphericalPointOfFocal a ξ η` is `a * sinh ξ`. -/
@[simp]
lemma spherical_radius_sphericalPointOfFocal (a ξ η : ℝ) :
    Spherical.radius (sphericalPointOfFocal a ξ η) = a * Real.sinh ξ := by
  simp only [sphericalPointOfFocal_eq_pointAt, spherical_radius_pointAt]

/-- The spherical polar angle of `sphericalPointOfFocal a ξ η` is `η`. -/
@[simp]
lemma spherical_polar_sphericalPointOfFocal (a ξ η : ℝ) :
    Spherical.polar (sphericalPointOfFocal a ξ η) = η := by
  simp only [sphericalPointOfFocal_eq_pointAt, spherical_polar_pointAt]

end Transitions

end Metrics

end GeneralRelativity
