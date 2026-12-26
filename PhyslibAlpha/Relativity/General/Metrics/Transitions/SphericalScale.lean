/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Basic

/-!

# Spherical scales

The radial and axial scales of the spherical chart.

## i. Overview

The spherical radial scale is `r²` and the spherical axial scale is `r² sin²θ`. Chart
transitions compare their own scales with these two quantities.

## ii. Key results

- `Metrics.Transitions.sphericalScale`, `sphericalAxialScale` : the two spherical scales.
- `Metrics.Transitions.sphericalScale_pointAt`, `sphericalAxialScale_pointAt` : the scales at a
  point with spatial coordinates `(u, v)`.

## iii. Table of contents

- A. Spherical scales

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

## A. Spherical scales

The spherical radial scale is `r²` and the spherical axial scale is `r² sin²θ`.

-/

/-- The squared spherical radial scale `r²` at a chart point. -/
noncomputable def sphericalScale (x : SpaceTime 3) : ℝ :=
  Spherical.radius x ^ 2

/-- The spherical axial scale `r² sin²θ` at a chart point. -/
noncomputable def sphericalAxialScale (x : SpaceTime 3) : ℝ :=
  Spherical.radius x ^ 2 * Real.sin (Spherical.polar x) ^ 2

/-- The squared spherical scale at a point with spatial coordinates `(u, v)`. -/
@[simp]
lemma sphericalScale_pointAt (u v : ℝ) : sphericalScale (pointAt u v) = u ^ 2 := by
  simp [sphericalScale]

/-- The spherical axial scale at a point with spatial coordinates `(u, v)`. -/
@[simp]
lemma sphericalAxialScale_pointAt (u v : ℝ) :
    sphericalAxialScale (pointAt u v) = u ^ 2 * Real.sin v ^ 2 := by
  simp [sphericalAxialScale]

end Transitions

end Metrics

end GeneralRelativity
