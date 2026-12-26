/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Mathematics.Analysis.ArctanIdentities
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Paraboloidal chart transitions

The exact quadratic coordinate change between the paraboloidal chart and the spherical chart.

## i. Overview

The paraboloidal chart has no focal parameter, so its conversion to the spherical chart is not a
parameter limit but an exact quadratic change of coordinates:
`r = (σ² + τ²)/2` and `θ = 2 arctan (τ / σ)`, equivalently
`σ = √(2r) cos (θ/2)` and `τ = √(2r) sin (θ/2)`. It preserves the axial scale exactly and turns
the common scale into `2r`. The inverse map `sphericalOfParaboloidal` realizes the first form, and
the two maps are inverse on the positive branch `σ > 0` and the strip `-π < θ < π`.

## ii. Key results

- `Metrics.Transitions.sphericalOfParaboloidal`,
  `paraboloidalOfSpherical_sphericalOfParaboloidal`,
  `sphericalOfParaboloidal_paraboloidalOfSpherical` : the exact quadratic link and its inverse on
  the positive branch.
- `Metrics.Transitions.paraboloidal_scale_comp_spherical`,
  `paraboloidal_axialScale_comp_spherical` : the exact algebraic relation between the two scales
  of the paraboloidal chart and the spherical coordinates.

## iii. Table of contents

- A. The paraboloidal and spherical charts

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

## A. The paraboloidal and spherical charts

The paraboloidal chart has no focal parameter, so its conversion to the spherical chart is not a
parameter limit but an exact quadratic change of coordinates:
`r = (σ² + τ²)/2` and `θ = 2 arctan (τ / σ)`, equivalently
`σ = √(2r) cos (θ/2)` and `τ = √(2r) sin (θ/2)`. It preserves the axial scale exactly and turns
the common scale into `2r`. The inverse map `sphericalOfParaboloidal` realizes the first form, and
the two maps are inverse on the positive branch `σ > 0` and the strip `-π < θ < π`.

-/

/-- The paraboloidal chart point corresponding to the spherical point `(r, θ)` under the exact
quadratic coordinate change `σ = √(2r) cos (θ/2)`, `τ = √(2r) sin (θ/2)`. -/
noncomputable def paraboloidalOfSpherical (r θ : ℝ) : SpaceTime 3 :=
  pointAt (Real.sqrt (2 * r) * Real.cos (θ / 2))
    (Real.sqrt (2 * r) * Real.sin (θ / 2))

/-- The paraboloidal point with spherical coordinates `(r, θ)` is the chart point with the
quadratic coordinates. -/
lemma paraboloidalOfSpherical_eq_pointAt (r θ : ℝ) :
    paraboloidalOfSpherical r θ =
      pointAt (Real.sqrt (2 * r) * Real.cos (θ / 2))
        (Real.sqrt (2 * r) * Real.sin (θ / 2)) :=
  rfl

/-- The spherical chart point corresponding to the paraboloidal point `(σ, τ)` under the exact
quadratic coordinate change `r = (σ² + τ²) / 2`, `θ = 2 arctan (τ / σ)`. -/
noncomputable def sphericalOfParaboloidal (σ τ : ℝ) : SpaceTime 3 :=
  pointAt ((σ ^ 2 + τ ^ 2) / 2) (2 * Real.arctan (τ / σ))

/-- The spherical point of the paraboloidal coordinates `(σ, τ)` is the chart point with radius
`(σ² + τ²) / 2` and angle `2 arctan (τ / σ)`. -/
lemma sphericalOfParaboloidal_eq_pointAt (σ τ : ℝ) :
    sphericalOfParaboloidal σ τ =
      pointAt ((σ ^ 2 + τ ^ 2) / 2) (2 * Real.arctan (τ / σ)) :=
  rfl

/-- The spherical radius of `sphericalOfParaboloidal σ τ`. -/
@[simp]
lemma spherical_radius_sphericalOfParaboloidal (σ τ : ℝ) :
    Spherical.radius (sphericalOfParaboloidal σ τ) = (σ ^ 2 + τ ^ 2) / 2 := by
  simp only [sphericalOfParaboloidal_eq_pointAt, spherical_radius_pointAt]

/-- The spherical polar angle of `sphericalOfParaboloidal σ τ`. -/
@[simp]
lemma spherical_polar_sphericalOfParaboloidal (σ τ : ℝ) :
    Spherical.polar (sphericalOfParaboloidal σ τ) = 2 * Real.arctan (τ / σ) := by
  simp only [sphericalOfParaboloidal_eq_pointAt, spherical_polar_pointAt]

/-- The paraboloidal radial coordinate of `paraboloidalOfSpherical r θ`. -/
@[simp]
lemma paraboloidal_radialCoord_paraboloidalOfSpherical (r θ : ℝ) :
    Paraboloidal.ParaboloidalMetric.radialCoord (paraboloidalOfSpherical r θ) =
      Real.sqrt (2 * r) * Real.cos (θ / 2) := by
  simp only [paraboloidalOfSpherical_eq_pointAt, paraboloidal_radialCoord_pointAt]

/-- The second paraboloidal coordinate of `paraboloidalOfSpherical r θ`. -/
@[simp]
lemma paraboloidal_polarAngle_paraboloidalOfSpherical (r θ : ℝ) :
    Paraboloidal.ParaboloidalMetric.polarAngle (paraboloidalOfSpherical r θ) =
      Real.sqrt (2 * r) * Real.sin (θ / 2) := by
  simp only [paraboloidalOfSpherical_eq_pointAt, paraboloidal_polarAngle_pointAt]

/-- The paraboloidal common scale for profile `f` at the spherical point `(r, θ)` is `2r`. -/
lemma paraboloidal_scale_comp_spherical (f : ℝ → ℝ) (r θ : ℝ) (hr : 0 ≤ r) :
    (Paraboloidal.ParaboloidalMetric.mk f).scale (paraboloidalOfSpherical r θ) = 2 * r := by
  have h2r : 0 ≤ 2 * r := by linarith
  simp only [Paraboloidal.ParaboloidalMetric.scale,
    paraboloidal_radialCoord_paraboloidalOfSpherical,
    paraboloidal_polarAngle_paraboloidalOfSpherical]
  simp only [mul_pow, Real.sq_sqrt h2r]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The paraboloidal axial scale for profile `f` at the spherical point `(r, θ)` is
`r² sin²θ`. -/
lemma paraboloidal_axialScale_comp_spherical (f : ℝ → ℝ) (r θ : ℝ) (hr : 0 ≤ r) :
    (Paraboloidal.ParaboloidalMetric.mk f).axialScale (paraboloidalOfSpherical r θ) =
      r ^ 2 * Real.sin θ ^ 2 := by
  have h2r : 0 ≤ 2 * r := by linarith
  simp only [Paraboloidal.ParaboloidalMetric.axialScale,
    paraboloidal_radialCoord_paraboloidalOfSpherical,
    paraboloidal_polarAngle_paraboloidalOfSpherical]
  simp only [mul_pow, Real.sq_sqrt h2r]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  rw [hsin]
  ring

/-- The paraboloidal common scale for profile `f` pulled back to `sphericalOfParaboloidal σ τ` is
`σ² + τ²`. -/
lemma paraboloidal_scale_comp_sphericalOfParaboloidal (f : ℝ → ℝ) (σ τ : ℝ) :
    (Paraboloidal.ParaboloidalMetric.mk f).scale
        (paraboloidalOfSpherical ((σ ^ 2 + τ ^ 2) / 2)
          (2 * Real.arctan (τ / σ))) =
      σ ^ 2 + τ ^ 2 := by
  have hr : 0 ≤ (σ ^ 2 + τ ^ 2) / 2 := by positivity
  rw [paraboloidal_scale_comp_spherical f ((σ ^ 2 + τ ^ 2) / 2)
    (2 * Real.arctan (τ / σ)) hr]
  ring

/-- The paraboloidal axial scale for profile `f` pulled back to `sphericalOfParaboloidal σ τ` is
`σ² τ²`. -/
lemma paraboloidal_axialScale_comp_sphericalOfParaboloidal (f : ℝ → ℝ) (σ τ : ℝ) :
    (Paraboloidal.ParaboloidalMetric.mk f).axialScale
        (paraboloidalOfSpherical ((σ ^ 2 + τ ^ 2) / 2)
          (2 * Real.arctan (τ / σ))) =
      σ ^ 2 * τ ^ 2 := by
  have hr : 0 ≤ (σ ^ 2 + τ ^ 2) / 2 := by positivity
  rw [paraboloidal_axialScale_comp_spherical f ((σ ^ 2 + τ ^ 2) / 2)
    (2 * Real.arctan (τ / σ)) hr, Real.sin_two_mul_arctan_div]
  by_cases hsum : σ ^ 2 + τ ^ 2 = 0
  · have hσ : σ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg τ]
    have hτ : τ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg τ]
    subst σ
    subst τ
    simp
  · field_simp [hsum]

/-- The two exact maps between the paraboloidal and spherical charts are inverse on the
positive branch `σ > 0`. -/
lemma paraboloidalOfSpherical_sphericalOfParaboloidal (σ τ : ℝ) (hσ : 0 < σ) :
    paraboloidalOfSpherical
        (Spherical.radius (sphericalOfParaboloidal σ τ))
        (Spherical.polar (sphericalOfParaboloidal σ τ)) = pointAt σ τ := by
  simp only [spherical_radius_sphericalOfParaboloidal,
    spherical_polar_sphericalOfParaboloidal]
  have h2 : 2 * ((σ ^ 2 + τ ^ 2) / 2) = σ ^ 2 + τ ^ 2 := by ring
  have hhalf : 2 * Real.arctan (τ / σ) / 2 = Real.arctan (τ / σ) := by ring
  have hcos := Real.sqrt_mul_cos_arctan_div σ τ hσ
  have hsin := Real.sqrt_mul_sin_arctan_div σ τ hσ
  rw [paraboloidalOfSpherical_eq_pointAt, pointAt_eq_pointAt]
  constructor
  · simpa [h2, hhalf] using hcos
  · simpa [h2, hhalf] using hsin

/-- The inverse paraboloidal-to-spherical map returns the spherical point on the open strip
`-π < θ < π` for `r > 0`. -/
lemma sphericalOfParaboloidal_paraboloidalOfSpherical (r θ : ℝ) (hr : 0 < r)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ < Real.pi) :
    sphericalOfParaboloidal
        (Real.sqrt (2 * r) * Real.cos (θ / 2))
        (Real.sqrt (2 * r) * Real.sin (θ / 2)) = pointAt r θ := by
  have h2r : 0 < 2 * r := by linarith
  have hsqr : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.2 h2r).ne'
  have hradius :
      ((Real.sqrt (2 * r) * Real.cos (θ / 2)) ^ 2 +
        (Real.sqrt (2 * r) * Real.sin (θ / 2)) ^ 2) / 2 = r := by
    calc
      ((Real.sqrt (2 * r) * Real.cos (θ / 2)) ^ 2 +
          (Real.sqrt (2 * r) * Real.sin (θ / 2)) ^ 2) / 2
          = (2 * r) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) / 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt h2r.le]
            ring
      _ = r := by rw [Real.sin_sq_add_cos_sq]; ring
  have hangle :
      2 * Real.arctan ((Real.sqrt (2 * r) * Real.sin (θ / 2)) /
        (Real.sqrt (2 * r) * Real.cos (θ / 2))) = θ := by
    rw [mul_div_mul_left _ _ hsqr, ← Real.tan_eq_sin_div_cos]
    have hhalf : -(Real.pi / 2) < θ / 2 ∧ θ / 2 < Real.pi / 2 := by
      constructor <;> linarith [Real.pi_pos]
    rw [Real.arctan_tan hhalf.1 hhalf.2]
    ring
  rw [sphericalOfParaboloidal_eq_pointAt, pointAt_eq_pointAt]
  exact ⟨hradius, hangle⟩

end Transitions

end Metrics

end GeneralRelativity
