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
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.SphericalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Spheroidal chart transitions

The prolate spheroidal chart limits to the spherical chart at focal parameter zero and to the
paraboloidal chart at focal parameter infinity.

## i. Overview

The prolate spheroidal chart with focal parameter `a` becomes the spherical chart when `a → 0`.
The identification is `r = a sinh ξ`, `θ = η`, so the spheroidal radial coordinate is
`ξ = arsinh (r / a)`. The inverse coordinate map is `sphericalOfSpheroidal`, and the two maps are
inverse for `a ≠ 0`. The two scales tend to the spherical scales while the time and radial
components keep the profile `f` and the Jacobian factor of the radial coordinate.

The paraboloidal chart is the limit of the prolate spheroidal chart as the focal parameter
`a → ∞`. The rescaling is `ξ = ε σ`, `η = ε τ` with `a = ε⁻²`, so `ε → 0` is the limit. The
coordinate differential `dη = ε dτ` supplies the factor `ε²` in the pulled-back angular scale.
The inverse map `paraboloidalOfSpheroidal` sends `(ξ, η)` to `(ξ / ε, η / ε)`; the two maps are
inverse for `ε ≠ 0`.

## ii. Key results

- `Metrics.Transitions.sphericalOfSpheroidal`,
  `sphericalOfSpheroidal_spheroidalOfSpherical`,
  `spheroidalOfSpherical_sphericalOfSpheroidal` : the spherical-spheroidal coordinate link and its
  inverse on `a ≠ 0`.
- `Metrics.Transitions.tendsto_spheroidal_scale_to_spherical`,
  `tendsto_spheroidal_axialScale_to_spherical` : the two spheroidal scales tend to the spherical
  scales as the focal parameter `a → 0`.
- `Metrics.Transitions.paraboloidalOfSpheroidal`,
  `paraboloidalOfSpheroidal_spheroidalOfParaboloidal`,
  `spheroidalOfParaboloidal_paraboloidalOfSpheroidal` : the spheroidal-paraboloidal coordinate link
  at focal parameter `a = ε⁻²` and its inverse on `ε ≠ 0`.
- `Metrics.Transitions.tendsto_spheroidal_pullback_scale_paraboloidal`,
  `tendsto_spheroidal_pullback_axialScale_paraboloidal` : the pulled-back spheroidal scales tend to
  the paraboloidal scales as the focal parameter `a = ε⁻² → ∞`.

## iii. Table of contents

- A. From the spheroidal chart to the spherical chart
- B. From the spheroidal chart to the paraboloidal chart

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

## A. From the spheroidal chart to the spherical chart

The prolate spheroidal chart with focal parameter `a` becomes the spherical chart when `a → 0`.
The identification is `r = a sinh ξ`, `θ = η`, so the spheroidal radial coordinate is
`ξ = arsinh (r / a)`. The inverse coordinate map is `sphericalOfSpheroidal`, and the two maps are
inverse for `a ≠ 0`. The two scales tend to the spherical scales while the time and radial
components keep the profile `f` and the Jacobian factor of the radial coordinate.

-/

/-- The spheroidal chart point with focal parameter `a` that corresponds to the spherical point
`(r, θ)` under `r = a sinh ξ` and `θ = η`. -/
noncomputable def spheroidalOfSpherical (a r θ : ℝ) : SpaceTime 3 :=
  focalPointOfSpherical a r θ

/-- The spheroidal point with spherical coordinates `(r, θ)` is the chart point with focal radius
`arsinh (r / a)` and angle `θ`. -/
lemma spheroidalOfSpherical_eq_pointAt (a r θ : ℝ) :
    spheroidalOfSpherical a r θ = pointAt (Real.arsinh (r / a)) θ :=
  rfl

/-- The spherical chart point corresponding to the spheroidal point `(ξ, η)` under
`r = a sinh ξ` and `θ = η`. -/
noncomputable def sphericalOfSpheroidal (a ξ η : ℝ) : SpaceTime 3 :=
  sphericalPointOfFocal a ξ η

/-- The spherical point of the spheroidal coordinates `(ξ, η)` is the chart point with radius
`a sinh ξ` and angle `η`. -/
lemma sphericalOfSpheroidal_eq_pointAt (a ξ η : ℝ) :
    sphericalOfSpheroidal a ξ η = pointAt (a * Real.sinh ξ) η :=
  rfl

/-- The radial coordinate of `spheroidalOfSpherical a r θ`. -/
@[simp]
lemma spheroidal_radialCoord_spheroidalOfSpherical (a r θ : ℝ) :
    Spheroidal.SpheroidalMetric.radialCoord (spheroidalOfSpherical a r θ) =
      Real.arsinh (r / a) := by
  simp only [spheroidalOfSpherical_eq_pointAt, spheroidal_radialCoord_pointAt]

/-- The angular coordinate of `spheroidalOfSpherical a r θ`. -/
@[simp]
lemma spheroidal_polarAngle_spheroidalOfSpherical (a r θ : ℝ) :
    Spheroidal.SpheroidalMetric.polarAngle (spheroidalOfSpherical a r θ) = θ := by
  simp only [spheroidalOfSpherical_eq_pointAt, spheroidal_polarAngle_pointAt]

/-- `sphericalOfSpheroidal` is a left inverse of `spheroidalOfSpherical` for `a ≠ 0`. -/
lemma sphericalOfSpheroidal_spheroidalOfSpherical (a r θ : ℝ) (ha : a ≠ 0) :
    sphericalOfSpheroidal a (Real.arsinh (r / a)) θ = pointAt r θ := by
  rw [sphericalOfSpheroidal_eq_pointAt, pointAt_eq_pointAt]
  constructor
  · rw [Real.sinh_arsinh]
    field_simp [ha]
  · rfl

/-- `spheroidalOfSpherical` is a left inverse of `sphericalOfSpheroidal` for `a ≠ 0`. -/
lemma spheroidalOfSpherical_sphericalOfSpheroidal (a ξ η : ℝ) (ha : a ≠ 0) :
    spheroidalOfSpherical a (a * Real.sinh ξ) η = pointAt ξ η := by
  rw [spheroidalOfSpherical_eq_pointAt, pointAt_eq_pointAt]
  constructor
  · rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh]
  · rfl

/-- The spherical scale at `sphericalOfSpheroidal a ξ η` is `a² sinh²ξ`. -/
lemma sphericalScale_comp_spheroidal (a ξ η : ℝ) :
    sphericalScale (sphericalOfSpheroidal a ξ η) = a ^ 2 * Real.sinh ξ ^ 2 := by
  simp only [sphericalScale, sphericalOfSpheroidal_eq_pointAt, spherical_radius_pointAt]
  ring

/-- The spherical axial scale at `sphericalOfSpheroidal a ξ η` is
`a² sinh²ξ sin²η`. -/
lemma sphericalAxialScale_comp_spheroidal (a ξ η : ℝ) :
    sphericalAxialScale (sphericalOfSpheroidal a ξ η) =
      a ^ 2 * Real.sinh ξ ^ 2 * Real.sin η ^ 2 := by
  simp only [sphericalAxialScale, sphericalOfSpheroidal_eq_pointAt, spherical_radius_pointAt,
    spherical_polar_pointAt]
  ring

/-- The spheroidal angular scale for profile `f` at the spherical point `(r, θ)` is
`r² + a² sin²θ`. -/
lemma spheroidal_scale_comp_spherical (f : ℝ → ℝ) (a r θ : ℝ) (ha : a ≠ 0) :
    (Spheroidal.SpheroidalMetric.mk a f).scale (spheroidalOfSpherical a r θ) =
      r ^ 2 + a ^ 2 * Real.sin θ ^ 2 := by
  simp only [Spheroidal.SpheroidalMetric.scale_eq,
    spheroidal_radialCoord_spheroidalOfSpherical,
    spheroidal_polarAngle_spheroidalOfSpherical, Real.sinh_arsinh]
  field_simp [ha]

/-- The spheroidal axial scale for profile `f` at the spherical point `(r, θ)` is
`r² sin²θ`. -/
lemma spheroidal_axialScale_comp_spherical (f : ℝ → ℝ) (a r θ : ℝ) (ha : a ≠ 0) :
    (Spheroidal.SpheroidalMetric.mk a f).axialScale (spheroidalOfSpherical a r θ) =
      r ^ 2 * Real.sin θ ^ 2 := by
  simp only [Spheroidal.SpheroidalMetric.axialScale_eq,
    spheroidal_radialCoord_spheroidalOfSpherical,
    spheroidal_polarAngle_spheroidalOfSpherical, Real.sinh_arsinh]
  field_simp [ha]

/-- The time-time component at the spherical point still carries the profile evaluated at
`ξ = arsinh (r / a)`. -/
lemma spheroidal_gComp_tt_comp_spherical (f : ℝ → ℝ) (a r θ : ℝ) (i : Fin 1) :
    (Spheroidal.SpheroidalMetric.mk a f).gComp (spheroidalOfSpherical a r θ)
        (Sum.inl i) (Sum.inl i) =
      -f (Real.arsinh (r / a)) := by
  simp only [Spheroidal.SpheroidalMetric.gComp_tt, spheroidal_radialCoord_spheroidalOfSpherical]

/-- The radial component at the spherical point carries the profile evaluated at
`ξ = arsinh (r / a)`. -/
lemma spheroidal_gComp_xixi_comp_spherical (f : ℝ → ℝ) (a r θ : ℝ) :
    (Spheroidal.SpheroidalMetric.mk a f).gComp (spheroidalOfSpherical a r θ)
        (Sum.inr 0) (Sum.inr 0) =
      (f (Real.arsinh (r / a)))⁻¹ := by
  simp only [Spheroidal.SpheroidalMetric.gComp_xixi,
    spheroidal_radialCoord_spheroidalOfSpherical]

/-- The spheroidal angular scale tends to `r²` as the focal parameter `a → 0`. -/
lemma tendsto_spheroidal_scale_to_spherical (f : ℝ → ℝ) (r θ : ℝ) :
    Tendsto (fun a : ℝ =>
        (Spheroidal.SpheroidalMetric.mk a f).scale (spheroidalOfSpherical a r θ))
      (𝓝[≠] 0) (𝓝 (r ^ 2)) := by
  have hcongr : (fun a : ℝ =>
        (Spheroidal.SpheroidalMetric.mk a f).scale (spheroidalOfSpherical a r θ)) =ᶠ[𝓝[≠] 0]
      fun a : ℝ => r ^ 2 + a ^ 2 * Real.sin θ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact spheroidal_scale_comp_spherical f a r θ (by simpa using ha)
  exact (Real.tendsto_const_add_sq_mul (r ^ 2) (Real.sin θ ^ 2)).congr' hcongr.symm

/-- The spheroidal axial scale tends to `r² sin²θ` as the focal parameter `a → 0`. -/
lemma tendsto_spheroidal_axialScale_to_spherical (f : ℝ → ℝ) (r θ : ℝ) :
    Tendsto (fun a : ℝ =>
        (Spheroidal.SpheroidalMetric.mk a f).axialScale (spheroidalOfSpherical a r θ))
      (𝓝[≠] 0) (𝓝 (r ^ 2 * Real.sin θ ^ 2)) := by
  have hcongr : (fun a : ℝ =>
        (Spheroidal.SpheroidalMetric.mk a f).axialScale (spheroidalOfSpherical a r θ)) =ᶠ[𝓝[≠] 0]
      fun _ : ℝ => r ^ 2 * Real.sin θ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact spheroidal_axialScale_comp_spherical f a r θ (by simpa using ha)
  have hlim : Tendsto (fun _ : ℝ => r ^ 2 * Real.sin θ ^ 2)
      (𝓝[≠] 0) (𝓝 (r ^ 2 * Real.sin θ ^ 2)) :=
    tendsto_const_nhds
  exact hlim.congr' hcongr.symm

/-!

## B. From the spheroidal chart to the paraboloidal chart

The paraboloidal chart is the limit of the prolate spheroidal chart as the focal parameter
`a → ∞`. The rescaling is `ξ = ε σ`, `η = ε τ` with `a = ε⁻²`, so `ε → 0` is the limit. The
coordinate differential `dη = ε dτ` supplies the factor `ε²` in the pulled-back angular scale.
The inverse map `paraboloidalOfSpheroidal` sends `(ξ, η)` to `(ξ / ε, η / ε)`; the two maps are
inverse for `ε ≠ 0`.

-/

/-- The spheroidal chart point with focal parameter `a = ε⁻²` corresponding to the paraboloidal
point `(σ, τ)` under `ξ = ε σ` and `η = ε τ`. -/
noncomputable def spheroidalOfParaboloidal (ε σ τ : ℝ) : SpaceTime 3 :=
  pointAt (ε * σ) (ε * τ)

/-- The spheroidal point of the paraboloidal coordinates `(σ, τ)` at scale `ε` is the chart point
`(ε σ, ε τ)`. -/
lemma spheroidalOfParaboloidal_eq_pointAt (ε σ τ : ℝ) :
    spheroidalOfParaboloidal ε σ τ = pointAt (ε * σ) (ε * τ) :=
  rfl

/-- The paraboloidal chart point corresponding to the spheroidal point `(ξ, η)` at focal
parameter `a = ε⁻²`, under `σ = ξ / ε` and `τ = η / ε`. -/
noncomputable def paraboloidalOfSpheroidal (ε ξ η : ℝ) : SpaceTime 3 :=
  pointAt (ξ / ε) (η / ε)

/-- The paraboloidal point of the spheroidal coordinates `(ξ, η)` at scale `ε` is the chart point
`(ξ / ε, η / ε)`. -/
lemma paraboloidalOfSpheroidal_eq_pointAt (ε ξ η : ℝ) :
    paraboloidalOfSpheroidal ε ξ η = pointAt (ξ / ε) (η / ε) :=
  rfl

/-- The paraboloidal radial coordinate of `paraboloidalOfSpheroidal ε ξ η`. -/
@[simp]
lemma paraboloidal_radialCoord_paraboloidalOfSpheroidal (ε ξ η : ℝ) :
    Paraboloidal.ParaboloidalMetric.radialCoord (paraboloidalOfSpheroidal ε ξ η) =
      ξ / ε := by
  simp only [paraboloidalOfSpheroidal_eq_pointAt, paraboloidal_radialCoord_pointAt]

/-- The second paraboloidal coordinate of `paraboloidalOfSpheroidal ε ξ η`. -/
@[simp]
lemma paraboloidal_polarAngle_paraboloidalOfSpheroidal (ε ξ η : ℝ) :
    Paraboloidal.ParaboloidalMetric.polarAngle (paraboloidalOfSpheroidal ε ξ η) =
      η / ε := by
  simp only [paraboloidalOfSpheroidal_eq_pointAt, paraboloidal_polarAngle_pointAt]

/-- `paraboloidalOfSpheroidal` is a left inverse of `spheroidalOfParaboloidal` for `ε ≠ 0`. -/
lemma paraboloidalOfSpheroidal_spheroidalOfParaboloidal (ε σ τ : ℝ) (hε : ε ≠ 0) :
    paraboloidalOfSpheroidal ε (ε * σ) (ε * τ) = pointAt σ τ := by
  rw [paraboloidalOfSpheroidal_eq_pointAt, pointAt_eq_pointAt]
  constructor <;> field_simp [hε]

/-- `spheroidalOfParaboloidal` is a left inverse of `paraboloidalOfSpheroidal` for `ε ≠ 0`. -/
lemma spheroidalOfParaboloidal_paraboloidalOfSpheroidal (ε ξ η : ℝ) (hε : ε ≠ 0) :
    spheroidalOfParaboloidal ε (ξ / ε) (η / ε) = pointAt ξ η := by
  rw [spheroidalOfParaboloidal_eq_pointAt, pointAt_eq_pointAt]
  constructor <;> field_simp [hε]

/-- The paraboloidal scale pulled back to the spheroidal point `(ξ / ε, η / ε)` is
`(ξ² + η²) / ε²`. -/
lemma paraboloidal_scale_pullback_spheroidal (f : ℝ → ℝ) (ε ξ η : ℝ) (hε : ε ≠ 0) :
    (Paraboloidal.ParaboloidalMetric.mk f).scale
        (paraboloidalOfSpheroidal ε ξ η) * ε ^ 2 =
      ξ ^ 2 + η ^ 2 := by
  simp only [Paraboloidal.ParaboloidalMetric.scale,
    paraboloidal_radialCoord_paraboloidalOfSpheroidal,
    paraboloidal_polarAngle_paraboloidalOfSpheroidal]
  field_simp [hε]

/-- The paraboloidal axial scale pulled back to the spheroidal point `(ξ / ε, η / ε)` is
`ξ² η² / ε⁴`. -/
lemma paraboloidal_axialScale_pullback_spheroidal (f : ℝ → ℝ) (ε ξ η : ℝ) :
    (Paraboloidal.ParaboloidalMetric.mk f).axialScale
        (paraboloidalOfSpheroidal ε ξ η) =
      ξ ^ 2 * η ^ 2 / ε ^ 4 := by
  simp only [Paraboloidal.ParaboloidalMetric.axialScale,
    paraboloidal_radialCoord_paraboloidalOfSpheroidal,
    paraboloidal_polarAngle_paraboloidalOfSpheroidal]
  ring

/-- The spheroidal angular scale pulled back to `(σ, τ)` and multiplied by the Jacobian factor
`ε²` of `dη = ε dτ`. -/
lemma spheroidal_scale_pullback_paraboloidal (f : ℝ → ℝ) (ε σ τ : ℝ) (hε : ε ≠ 0) :
    (Spheroidal.SpheroidalMetric.mk ((ε ^ 2)⁻¹) f).scale
        (spheroidalOfParaboloidal ε σ τ) * ε ^ 2 =
      (Real.sinh (ε * σ) ^ 2 + Real.sin (ε * τ) ^ 2) / ε ^ 2 := by
  simp only [Spheroidal.SpheroidalMetric.scale_eq, spheroidalOfParaboloidal,
    spheroidal_radialCoord_pointAt, spheroidal_polarAngle_pointAt]
  field_simp [hε]

/-- The spheroidal axial scale pulled back to `(σ, τ)` factors into the two rescaled
elementary functions. -/
lemma spheroidal_axialScale_pullback_paraboloidal (f : ℝ → ℝ) (ε σ τ : ℝ) (hε : ε ≠ 0) :
    (Spheroidal.SpheroidalMetric.mk ((ε ^ 2)⁻¹) f).axialScale
        (spheroidalOfParaboloidal ε σ τ) =
      (Real.sinh (ε * σ) / ε) ^ 2 * (Real.sin (ε * τ) / ε) ^ 2 := by
  simp only [Spheroidal.SpheroidalMetric.axialScale_eq, spheroidalOfParaboloidal,
    spheroidal_radialCoord_pointAt, spheroidal_polarAngle_pointAt]
  field_simp [hε]

/-- The pulled-back spheroidal angular scale tends to the paraboloidal scale `σ² + τ²` as the
focal parameter `a = ε⁻² → ∞`. -/
lemma tendsto_spheroidal_pullback_scale_paraboloidal (f : ℝ → ℝ) (σ τ : ℝ) :
    Tendsto (fun ε : ℝ =>
        (Spheroidal.SpheroidalMetric.mk ((ε ^ 2)⁻¹) f).scale
          (spheroidalOfParaboloidal ε σ τ) * ε ^ 2)
      (𝓝[≠] 0) (𝓝 (σ ^ 2 + τ ^ 2)) := by
  have hcongr : (fun ε : ℝ =>
        (Spheroidal.SpheroidalMetric.mk ((ε ^ 2)⁻¹) f).scale
          (spheroidalOfParaboloidal ε σ τ) * ε ^ 2) =ᶠ[𝓝[≠] 0]
      fun ε : ℝ => Real.sinh (ε * σ) ^ 2 / ε ^ 2 + Real.sin (ε * τ) ^ 2 / ε ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := by simpa using hε
    rw [spheroidal_scale_pullback_paraboloidal f ε σ τ hε0]
    field_simp [hε0]
  have hlim : Tendsto (fun ε : ℝ =>
        Real.sinh (ε * σ) ^ 2 / ε ^ 2 + Real.sin (ε * τ) ^ 2 / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (σ ^ 2 + τ ^ 2)) :=
    (Real.tendsto_sinh_sq_div_sq σ).add (Real.tendsto_sin_sq_div_sq τ)
  exact hlim.congr' hcongr.symm

/-- The pulled-back spheroidal axial scale tends to the paraboloidal axial scale `σ²τ²` as the
focal parameter `a = ε⁻² → ∞`. -/
lemma tendsto_spheroidal_pullback_axialScale_paraboloidal (f : ℝ → ℝ) (σ τ : ℝ) :
    Tendsto (fun ε : ℝ =>
        (Spheroidal.SpheroidalMetric.mk ((ε ^ 2)⁻¹) f).axialScale
          (spheroidalOfParaboloidal ε σ τ))
      (𝓝[≠] 0) (𝓝 (σ ^ 2 * τ ^ 2)) := by
  have hcongr : (fun ε : ℝ =>
        (Spheroidal.SpheroidalMetric.mk ((ε ^ 2)⁻¹) f).axialScale
          (spheroidalOfParaboloidal ε σ τ)) =ᶠ[𝓝[≠] 0]
      fun ε : ℝ => (Real.sinh (ε * σ) / ε) ^ 2 * (Real.sin (ε * τ) / ε) ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact spheroidal_axialScale_pullback_paraboloidal f ε σ τ (by simpa using hε)
  have hlim : Tendsto (fun ε : ℝ =>
        (Real.sinh (ε * σ) / ε) ^ 2 * (Real.sin (ε * τ) / ε) ^ 2)
      (𝓝[≠] 0) (𝓝 (σ ^ 2 * τ ^ 2)) := by
    have h1 : Tendsto (fun ε : ℝ => (Real.sinh (ε * σ) / ε) ^ 2)
        (𝓝[≠] 0) (𝓝 (σ ^ 2)) := by
      simpa using (Real.tendsto_sinh_mul_div σ).pow 2
    have h2 : Tendsto (fun ε : ℝ => (Real.sin (ε * τ) / ε) ^ 2)
        (𝓝[≠] 0) (𝓝 (τ ^ 2)) := by
      simpa using (Real.tendsto_sin_mul_div τ).pow 2
    simpa using h1.mul h2
  exact hlim.congr' hcongr.symm

end Transitions

end Metrics

end GeneralRelativity
