/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhyslibAlpha.Mathematics.Analysis.ElementaryLimits
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.FocalCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Hyperboloidal chart transitions

The focal-parameter limit that turns the hyperboloidal chart into the spherical chart.

## i. Overview

The hyperboloidal chart is the oblate companion of the spheroidal chart. Its scales
`a²(cosh²μ - sin²ν)` and `a² cosh²μ sin²ν` also tend to the spherical scales as the focal
parameter `a → 0` with `r = a sinh μ` and `θ = ν`. The profile keeps the parameter `a` through
`cosh μ = √(1 + r²/a²)`, so the common scale tends to `r²` and the axial scale tends to
`r² sin²θ`.

## ii. Key results

- `Metrics.Transitions.hyperboloidalOfSpherical`,
  `sphericalOfHyperboloidal_hyperboloidalOfSpherical`,
  `hyperboloidalOfSpherical_sphericalOfHyperboloidal` : the hyperboloidal-spherical coordinate
  link and its inverse on `a ≠ 0`.
- `Metrics.Transitions.tendsto_hyperboloidal_scale_to_spherical`,
  `tendsto_hyperboloidal_axialScale_to_spherical` : the two hyperboloidal scales tend to the
  spherical scales as the focal parameter `a → 0`.

## iii. Table of contents

- A. From the hyperboloidal chart to the spherical chart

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

## A. From the hyperboloidal chart to the spherical chart

The hyperboloidal chart is the oblate companion of the spheroidal chart. Its scales
`a²(cosh²μ - sin²ν)` and `a² cosh²μ sin²ν` also tend to the spherical scales as the focal
parameter `a → 0` with `r = a sinh μ` and `θ = ν`. The profile keeps the parameter `a` through
`cosh μ = √(1 + r²/a²)`, so the common scale tends to `r²` and the axial scale tends to
`r² sin²θ`.

-/

/-- The hyperboloidal chart point with focal parameter `a` that corresponds to the spherical
point `(r, θ)` under `r = a sinh μ` and `θ = ν`. -/
noncomputable def hyperboloidalOfSpherical (a r θ : ℝ) : SpaceTime 3 :=
  focalPointOfSpherical a r θ

/-- The hyperboloidal point with spherical coordinates `(r, θ)` is the chart point with
focal radius `arsinh (r / a)` and angle `θ`. -/
lemma hyperboloidalOfSpherical_eq_pointAt (a r θ : ℝ) :
    hyperboloidalOfSpherical a r θ = pointAt (Real.arsinh (r / a)) θ :=
  rfl

/-- The spherical chart point corresponding to the hyperboloidal point `(μ, ν)` under
`r = a sinh μ` and `θ = ν`. -/
noncomputable def sphericalOfHyperboloidal (a μ ν : ℝ) : SpaceTime 3 :=
  sphericalPointOfFocal a μ ν

/-- The spherical point of the hyperboloidal coordinates `(μ, ν)` is the chart point with radius
`a sinh μ` and angle `ν`. -/
lemma sphericalOfHyperboloidal_eq_pointAt (a μ ν : ℝ) :
    sphericalOfHyperboloidal a μ ν = pointAt (a * Real.sinh μ) ν :=
  rfl

/-- The radial coordinate of `hyperboloidalOfSpherical a r θ`. -/
@[simp]
lemma hyperboloidal_radialCoord_hyperboloidalOfSpherical (a r θ : ℝ) :
    Hyperboloidal.HyperboloidalMetric.radialCoord (hyperboloidalOfSpherical a r θ) =
      Real.arsinh (r / a) := by
  simp only [hyperboloidalOfSpherical_eq_pointAt, hyperboloidal_radialCoord_pointAt]

/-- The angular coordinate of `hyperboloidalOfSpherical a r θ`. -/
@[simp]
lemma hyperboloidal_polarAngle_hyperboloidalOfSpherical (a r θ : ℝ) :
    Hyperboloidal.HyperboloidalMetric.polarAngle (hyperboloidalOfSpherical a r θ) = θ := by
  simp only [hyperboloidalOfSpherical_eq_pointAt, hyperboloidal_polarAngle_pointAt]

/-- `sphericalOfHyperboloidal` is a left inverse of `hyperboloidalOfSpherical` for `a ≠ 0`. -/
lemma sphericalOfHyperboloidal_hyperboloidalOfSpherical (a r θ : ℝ) (ha : a ≠ 0) :
    sphericalOfHyperboloidal a (Real.arsinh (r / a)) θ = pointAt r θ := by
  rw [sphericalOfHyperboloidal_eq_pointAt, pointAt_eq_pointAt]
  constructor
  · rw [Real.sinh_arsinh]
    field_simp [ha]
  · rfl

/-- `hyperboloidalOfSpherical` is a left inverse of `sphericalOfHyperboloidal` for `a ≠ 0`. -/
lemma hyperboloidalOfSpherical_sphericalOfHyperboloidal (a μ ν : ℝ) (ha : a ≠ 0) :
    hyperboloidalOfSpherical a (a * Real.sinh μ) ν = pointAt μ ν := by
  rw [hyperboloidalOfSpherical_eq_pointAt, pointAt_eq_pointAt]
  constructor
  · rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh]
  · rfl

/-- The common hyperboloidal scale for profile `f` at the spherical point `(r, θ)` is
`r² + a² cos²θ`. -/
lemma hyperboloidal_scale_comp_spherical (f : ℝ → ℝ) (a r θ : ℝ) (ha : a ≠ 0) :
    (Hyperboloidal.HyperboloidalMetric.mk a f).scale (hyperboloidalOfSpherical a r θ) =
      r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
  have hcosh : Real.cosh (Real.arsinh (r / a)) ^ 2 = 1 + (r / a) ^ 2 := by
    rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity)]
  simp only [Hyperboloidal.HyperboloidalMetric.scale_eq,
    hyperboloidal_radialCoord_hyperboloidalOfSpherical,
    hyperboloidal_polarAngle_hyperboloidalOfSpherical]
  rw [hcosh]
  field_simp [ha]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The axial hyperboloidal scale for profile `f` at the spherical point `(r, θ)` is
`(r² + a²) sin²θ`. -/
lemma hyperboloidal_axialScale_comp_spherical (f : ℝ → ℝ) (a r θ : ℝ) (ha : a ≠ 0) :
    (Hyperboloidal.HyperboloidalMetric.mk a f).axialScale (hyperboloidalOfSpherical a r θ) =
      r ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 := by
  have hcosh : Real.cosh (Real.arsinh (r / a)) ^ 2 = 1 + (r / a) ^ 2 := by
    rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity)]
  simp only [Hyperboloidal.HyperboloidalMetric.axialScale_eq,
    hyperboloidal_radialCoord_hyperboloidalOfSpherical,
    hyperboloidal_polarAngle_hyperboloidalOfSpherical]
  rw [hcosh]
  field_simp [ha]
  ring

/-- The common hyperboloidal scale for profile `f` tends to `r²` as the focal parameter `a → 0`. -/
lemma tendsto_hyperboloidal_scale_to_spherical (f : ℝ → ℝ) (r θ : ℝ) :
    Tendsto (fun a : ℝ =>
        (Hyperboloidal.HyperboloidalMetric.mk a f).scale (hyperboloidalOfSpherical a r θ))
      (𝓝[≠] 0) (𝓝 (r ^ 2)) := by
  have hcongr : (fun a : ℝ =>
        (Hyperboloidal.HyperboloidalMetric.mk a f).scale (hyperboloidalOfSpherical a r θ))
      =ᶠ[𝓝[≠] 0] fun a : ℝ => r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact hyperboloidal_scale_comp_spherical f a r θ (by simpa using ha)
  exact (Real.tendsto_const_add_sq_mul (r ^ 2) (Real.cos θ ^ 2)).congr' hcongr.symm

/-- The axial hyperboloidal scale for profile `f` tends to `r² sin²θ` as the focal parameter
`a → 0`. -/
lemma tendsto_hyperboloidal_axialScale_to_spherical (f : ℝ → ℝ) (r θ : ℝ) :
    Tendsto (fun a : ℝ =>
        (Hyperboloidal.HyperboloidalMetric.mk a f).axialScale
          (hyperboloidalOfSpherical a r θ))
      (𝓝[≠] 0) (𝓝 (r ^ 2 * Real.sin θ ^ 2)) := by
  have hcongr : (fun a : ℝ =>
        (Hyperboloidal.HyperboloidalMetric.mk a f).axialScale
          (hyperboloidalOfSpherical a r θ))
      =ᶠ[𝓝[≠] 0] fun a : ℝ => r ^ 2 * Real.sin θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact hyperboloidal_axialScale_comp_spherical f a r θ (by simpa using ha)
  exact (Real.tendsto_const_add_sq_mul (r ^ 2 * Real.sin θ ^ 2) (Real.sin θ ^ 2)).congr'
    hcongr.symm

end Transitions

end Metrics

end GeneralRelativity
