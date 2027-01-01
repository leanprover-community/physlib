/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic

/-!

# The spherical chart point

The chart point with time zero and spherical coordinates `(r, θ)`.

## i. Overview

The spherical chart carries its time in slot `0`, the radial coordinate `r` in slot `1` and the
polar angle `θ` in slot `2`. The chart point sets the azimuth to zero.

## ii. Key results

- `Metrics.Spherical.pointAt` : the chart point with time zero and spherical coordinates.
- `Metrics.Spherical.radius_pointAt`, `polar_pointAt` : its radial and polar coordinates.

## iii. Table of contents

- A. Chart point

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Spherical

open SpaceTime

/-!

## A. Chart point

The chart point sets the time and azimuth to zero.

-/

/-- The chart point with time `0`, radius `r`, polar angle `θ` and azimuth `0`. -/
def pointAt (r θ : ℝ) : SpaceTime 3 :=
  ⟨fun i => Sum.elim (fun _ => 0) (fun k => ![r, θ, 0] k) i⟩

/-- The radial coordinate of `pointAt r θ` is `r`. -/
@[simp]
lemma radius_pointAt (r θ : ℝ) : radius (pointAt r θ) = r := by
  simp [radius, pointAt]

/-- The polar angle of `pointAt r θ` is `θ`. -/
@[simp]
lemma polar_pointAt (r θ : ℝ) : polar (pointAt r θ) = θ := by
  simp [polar, pointAt]

end Metrics.Spherical

end GeneralRelativity
