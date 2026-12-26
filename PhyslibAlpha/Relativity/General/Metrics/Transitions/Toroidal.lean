/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.SphericalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Toroidal chart transitions

The exact link between the toroidal chart scales and the spherical scales.

## i. Overview

The toroidal coordinates `x = a sinh ξ cos φ / D`, `y = a sinh ξ sin φ / D`,
`z = a sin η / D` with `D = cosh ξ - cos η` give the spherical radius
`r = a √((cosh ξ + cos η) / D)` and the angle `cos θ = sin η / √(cosh²ξ - cos²η)`. At that
spherical point the axial toroidal scale `a² sinh²ξ / D²` equals `r² sin²θ` exactly, and the
common toroidal scale `a² / D²` is the spherical scale `r²` divided by `cosh²ξ - cos²η`.

## ii. Key results

- `Metrics.Transitions.sphericalOfToroidal`,
  `sphericalScale_sphericalOfToroidal`, `sphericalAxialScale_sphericalOfToroidal` : the exact
  algebraic link between the toroidal scales and the spherical scales at the same chart point.

## iii. Table of contents

- A. The toroidal chart and the spherical chart

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

open SpaceTime Filter Topology

/-!

## A. The toroidal chart and the spherical chart

The toroidal coordinates `x = a sinh ξ cos φ / D`, `y = a sinh ξ sin φ / D`,
`z = a sin η / D` with `D = cosh ξ - cos η` give the spherical radius
`r = a √((cosh ξ + cos η) / D)` and the angle `cos θ = sin η / √(cosh²ξ - cos²η)`. At that
spherical point the axial toroidal scale `a² sinh²ξ / D²` equals `r² sin²θ` exactly, and the
common toroidal scale `a² / D²` is the spherical scale `r²` divided by `cosh²ξ - cos²η`.

-/

/-- The spherical chart point of flat space at the toroidal point `(ξ, η)`. -/
noncomputable def sphericalOfToroidal (a ξ η : ℝ) : SpaceTime 3 :=
  pointAt
    (a * Real.sqrt ((Real.cosh ξ + Real.cos η) / (Real.cosh ξ - Real.cos η)))
    (Real.arccos (Real.sin η / Real.sqrt (Real.cosh ξ ^ 2 - Real.cos η ^ 2)))

/-- The toroidal chart point is the chart point with the toroidal spherical radius and polar
angle. -/
lemma sphericalOfToroidal_eq_pointAt (a ξ η : ℝ) :
    sphericalOfToroidal a ξ η =
      pointAt
        (a * Real.sqrt ((Real.cosh ξ + Real.cos η) / (Real.cosh ξ - Real.cos η)))
        (Real.arccos (Real.sin η / Real.sqrt (Real.cosh ξ ^ 2 - Real.cos η ^ 2))) :=
  rfl

/-- The spherical radius of `sphericalOfToroidal a ξ η`. -/
@[simp]
lemma spherical_radius_sphericalOfToroidal (a ξ η : ℝ) :
    Spherical.radius (sphericalOfToroidal a ξ η) =
      a * Real.sqrt ((Real.cosh ξ + Real.cos η) / (Real.cosh ξ - Real.cos η)) := by
  simp only [sphericalOfToroidal_eq_pointAt, spherical_radius_pointAt]

/-- The spherical polar angle of `sphericalOfToroidal a ξ η`. -/
@[simp]
lemma spherical_polar_sphericalOfToroidal (a ξ η : ℝ) :
    Spherical.polar (sphericalOfToroidal a ξ η) =
      Real.arccos (Real.sin η / Real.sqrt (Real.cosh ξ ^ 2 - Real.cos η ^ 2)) := by
  simp only [sphericalOfToroidal_eq_pointAt, spherical_polar_pointAt]

/-- The squared sine of the spherical polar angle of the toroidal chart point is
`sinh²ξ / (cosh²ξ - cos²η)`. -/
lemma sin_sq_polar_sphericalOfToroidal (a ξ η : ℝ) (hs : Real.sinh ξ ≠ 0) :
    Real.sin (Spherical.polar (sphericalOfToroidal a ξ η)) ^ 2 =
      Real.sinh ξ ^ 2 / (Real.cosh ξ ^ 2 - Real.cos η ^ 2) := by
  simp only [spherical_polar_sphericalOfToroidal]
  have hC : 1 < Real.cosh ξ := Real.one_lt_cosh.mpr (Real.sinh_ne_zero.mp hs)
  have hcos_sq : Real.cos η ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq η, sq_nonneg (Real.sin η)]
  have hC2 : 1 < Real.cosh ξ ^ 2 := by
    nlinarith [sq_nonneg (Real.cosh ξ - 1)]
  have hden_pos : 0 < Real.cosh ξ ^ 2 - Real.cos η ^ 2 := by nlinarith
  have hsq : (Real.sin η / Real.sqrt (Real.cosh ξ ^ 2 - Real.cos η ^ 2)) ^ 2 =
      Real.sin η ^ 2 / (Real.cosh ξ ^ 2 - Real.cos η ^ 2) := by
    rw [div_pow, Real.sq_sqrt hden_pos.le]
  have hnum : Real.cosh ξ ^ 2 - Real.cos η ^ 2 - Real.sin η ^ 2 = Real.sinh ξ ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ξ, Real.sin_sq_add_cos_sq η]
  have hnonneg : 0 ≤ 1 - (Real.sin η / Real.sqrt
      (Real.cosh ξ ^ 2 - Real.cos η ^ 2)) ^ 2 := by
    rw [hsq, sub_nonneg, div_le_one hden_pos]
    nlinarith [Real.cosh_sq_sub_sinh_sq ξ, Real.sin_sq_add_cos_sq η]
  rw [Real.sin_arccos, Real.sq_sqrt hnonneg, hsq]
  field_simp [hden_pos.ne']
  nlinarith [hnum]

/-- The spherical common scale for toroidal metric `S` at `sphericalOfToroidal S.a ξ η` is the
spherical scale of the toroidal chart point times `cosh²ξ - cos²η`. -/
lemma sphericalScale_sphericalOfToroidal (S : Toroidal.ToroidalMetric) (ξ η : ℝ)
    (hD : 0 < Real.cosh ξ - Real.cos η) (hP : 0 < Real.cosh ξ + Real.cos η) :
    sphericalScale (sphericalOfToroidal S.a ξ η) =
      S.scale (pointAt ξ η) * (Real.cosh ξ ^ 2 - Real.cos η ^ 2) := by
  have hratio_nonneg :
      0 ≤ (Real.cosh ξ + Real.cos η) / (Real.cosh ξ - Real.cos η) :=
    div_nonneg hP.le hD.le
  simp only [sphericalScale, spherical_radius_sphericalOfToroidal,
    Toroidal.ToroidalMetric.scale, toroidal_xiCoord_pointAt, toroidal_etaCoord_pointAt]
  rw [mul_pow, Real.sq_sqrt hratio_nonneg]
  have hden_ident : Real.cosh ξ ^ 2 - Real.cos η ^ 2 =
      (Real.cosh ξ - Real.cos η) * (Real.cosh ξ + Real.cos η) := by ring
  rw [hden_ident]
  field_simp [hD.ne', hP.ne']

/-- The spherical axial scale for toroidal metric `S` at `sphericalOfToroidal S.a ξ η` equals the
Toroidal axial scale. -/
lemma sphericalAxialScale_sphericalOfToroidal (S : Toroidal.ToroidalMetric) (ξ η : ℝ)
    (hs : Real.sinh ξ ≠ 0) :
    sphericalAxialScale (sphericalOfToroidal S.a ξ η) =
      S.axialScale (pointAt ξ η) := by
  have hC : 1 < Real.cosh ξ := Real.one_lt_cosh.mpr (Real.sinh_ne_zero.mp hs)
  have hcos := abs_le.mp (Real.abs_cos_le_one η)
  have hD : 0 < Real.cosh ξ - Real.cos η := by linarith [hcos.2]
  have hP : 0 < Real.cosh ξ + Real.cos η := by linarith [hcos.1]
  have hratio_nonneg :
      0 ≤ (Real.cosh ξ + Real.cos η) / (Real.cosh ξ - Real.cos η) :=
    div_nonneg hP.le hD.le
  simp only [sphericalAxialScale, Toroidal.ToroidalMetric.axialScale,
    toroidal_xiCoord_pointAt, toroidal_etaCoord_pointAt]
  rw [spherical_radius_sphericalOfToroidal, sin_sq_polar_sphericalOfToroidal S.a ξ η hs,
    mul_pow, Real.sq_sqrt hratio_nonneg]
  have hden_ident : Real.cosh ξ ^ 2 - Real.cos η ^ 2 =
      (Real.cosh ξ - Real.cos η) * (Real.cosh ξ + Real.cos η) := by ring
  rw [hden_ident]
  field_simp [hD.ne', hP.ne']

end Transitions

end Metrics

end GeneralRelativity
