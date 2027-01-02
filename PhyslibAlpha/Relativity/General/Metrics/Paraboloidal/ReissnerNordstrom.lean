/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.General.Metrics.ReissnerNordstrom
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.EinsteinCurv
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.KretschmannValue

/-!

# The Reissner–Nordström profile in the static paraboloidal chart

The profile `f(r) = 1 - 2M/r + Q²/r²` as a member of the chart, with the derivatives that the
curvature lemmas ask for and the vanishing of its off-diagonal components.

## i. Overview

The Reissner–Nordström spacetime describes a charged mass: the radial coordinate `σ` and the
second coordinate `τ` carry the profile `f(r) = 1 - 2M/r + Q²/r²`, where `M` is the mass and `Q`
the electric charge in geometric units, and the chart metric is `ds² = -f(σ) dt² + f(σ)⁻¹ dσ² +
(σ² + τ²) dτ² + σ²τ² dφ²`. Setting `Q = 0` leaves the Schwarzschild profile, so the term `Q²/r²`
is the only difference in the curvature, and the charts of this family share the profile while
differing in their spatial scales.

Section B records the derivative `f' = 2M/r² - 2Q²/r³` and the differentiability of `f` and of `f'`
away from the horizon, so that the curvature lemmas of the chart apply without a caller identifying
`deriv` itself. Section C applies the off-diagonal vanishing of `ricciComp_eq_zero_of_ne` and
`einsteinComp_eq_zero_of_ne`, and section D evaluates the Kretschmann scalar and the Einstein
components for the profile.

The horizons are the roots of `r² - 2Mr + Q² = 0`, which the chart excludes automatically through
`f(r) ≠ 0`.

## ii. Key results

- `ParaboloidalMetric.reissnerNordstrom` : the profile `f(r) = 1 - 2M/r + Q²/r²` as a member of the
  chart.
- `ReissnerNordstrom.deriv_profile` : `f' = 2M/r² - 2Q²/r³` away from `r = 0`.
- `ReissnerNordstrom.deriv_deriv_profile` : `f'' = -4M/r³ + 6Q²/r⁴` away from `r = 0`.
- `ReissnerNordstrom.differentiableAt_deriv_profile` : `f'` is differentiable away from `r = 0`.
- `ReissnerNordstrom.contDiffAt_profile` : `f` is `C²` away from `r = 0`.
- `ParaboloidalMetric.reissnerNordstrom_ricciComp_eq_zero` : `Ric_{σν} = 0` off the pair `(σ, τ)`.
- `ParaboloidalMetric.reissnerNordstrom_einsteinComp_eq_zero` : `G_{σν} = 0` off the pair `(σ, τ)`.
- `ParaboloidalMetric.reissnerNordstrom_kretschmann` : the value of the Kretschmann scalar for the
  profile.
- `ParaboloidalMetric.reissnerNordstrom_einstein_*` : the components of the Einstein tensor for the
  profile.

## iii. Table of contents

- A. The metric
- B. Derivatives of the radial metric function
- C. The off-diagonal components
- D. The Kretschmann and Einstein values of the profile

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 31 (Sec. 31.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## A. The metric

The charge enters through `Q²/r²`, so the profile agrees with Schwarzschild exactly when `Q = 0`.

-/

/-- The Reissner–Nordström profile `f(r) = 1 - 2M/r + Q²/r²` as static paraboloidal metric: the
chart metric with radial metric function the profile. -/
noncomputable def reissnerNordstrom (M Q : ℝ) : ParaboloidalMetric where

  metricFn := (ReissnerNordstrom.geometric M Q).profile

/-!

## B. Derivatives of the radial metric function

The profile is the shared function `Metrics.ReissnerNordstrom.profile`, so its derivative and the
differentiability of `f` and of `f'` are the statements proved once for the whole family; the chart
only has to note which profile it carries.

-/
/-!

## C. The off-diagonal components

The vanishing holds off the pair `(σ, τ)` for every profile, so the Reissner–Nordström case needs
nothing beyond the differentiability of Section B.

-/

/-- The off-diagonal Ricci components of the Reissner–Nordström metric vanish off the pair
`(σ, τ)`. -/
lemma reissnerNordstrom_ricciComp_eq_zero (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0)
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hστ : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hτσ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    (reissnerNordstrom M Q).toCoordinateMetric.ricciComp x σ ν = 0 :=
  ricciComp_eq_zero_of_ne (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr) hσν hστ hτσ

/-- The off-diagonal Einstein components of the Reissner–Nordström metric vanish off the pair
`(σ, τ)`. -/
lemma reissnerNordstrom_einsteinComp_eq_zero (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0)
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hστ : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hτσ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x σ ν = 0 :=
  einsteinComp_eq_zero_of_ne (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr) hσν hστ hτσ

/-!

## D. The Kretschmann and Einstein values of the profile

The values of `KretschmannValue` and `EinsteinCurv` are stated for an arbitrary profile;
replacing `f`, its first derivative and its second derivative leaves expressions in `M`,
`Q` and the coordinates only.

-/

/-- The Kretschmann scalar of the Reissner–Nordström profile, written without any
`deriv`. -/
lemma reissnerNordstrom_kretschmann (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    kretschmann (reissnerNordstrom M Q) x =
4 * (((reissnerNordstrom M Q).ginvComp x (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0 : Fin 1 ⊕ Fin 3)
      * (reissnerNordstrom M Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin 3)
      * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4)
      / 2) ^ 2 + ((reissnerNordstrom M
      Q).ginvComp x (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom M
      Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom M
      Q).metricFn (radialCoord x) * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * radialCoord x / 2) ^ 2 + ((reissnerNordstrom M Q).ginvComp x (Sum.inl 0 : Fin 1 ⊕ Fin 3)
      (Sum.inl 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom M Q).ginvComp x (Sum.inr 2 : Fin 1 ⊕ Fin 3)
      (Sum.inr 2 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom M Q).metricFn (radialCoord x) * (2 * M
      / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * radialCoord x * polarAngle x ^ 2 / 2) ^ 2
      + ((reissnerNordstrom M Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin 3)
      * (reissnerNordstrom M Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin 3)
      * (-1 + radialCoord x ^ 2 * ((reissnerNordstrom M Q).scale x)⁻¹ - (2 * M / radialCoord x ^ 2
      - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x
      * ((reissnerNordstrom M Q).metricFn (radialCoord
      x))⁻¹ * (1 / 2))) ^ 2 + ((reissnerNordstrom M Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin 3)
      (Sum.inr 0 : Fin 1 ⊕ Fin 3) * (reissnerNordstrom M Q).ginvComp x (Sum.inr 2 : Fin 1 ⊕ Fin 3)
      (Sum.inr 2 : Fin 1 ⊕ Fin 3) * -((2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * radialCoord x * polarAngle x ^ 2 / (2 * (reissnerNordstrom M Q).metricFn (radialCoord x))))
      ^ 2 + ((reissnerNordstrom M Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin
      3) * (reissnerNordstrom M Q).ginvComp x (Sum.inr 2 : Fin 1 ⊕ Fin 3) (Sum.inr 2 : Fin 1 ⊕ Fin
      3) * (radialCoord x ^ 2 - radialCoord x ^ 2 * polarAngle x ^ 2 * (reissnerNordstrom M
      Q).metricFn (radialCoord x) - radialCoord x ^ 4 * ((reissnerNordstrom M Q).scale x)⁻¹)) ^ 2)
      + 8 * ((reissnerNordstrom M Q).ginvComp x (Sum.inr 0 : Fin 1 ⊕ Fin 3) (Sum.inr 0 : Fin 1 ⊕ Fin
      3) * (reissnerNordstrom M Q).ginvComp x (Sum.inr 1 : Fin 1 ⊕ Fin 3) (Sum.inr 1 : Fin 1 ⊕ Fin
      3) * ((reissnerNordstrom M Q).ginvComp x (Sum.inr 2 : Fin 1 ⊕ Fin 3) (Sum.inr 2 : Fin 1 ⊕ Fin
      3)) ^ 2 * (-(radialCoord x * polarAngle x) + radialCoord x ^ 3 * polarAngle x
      * ((reissnerNordstrom M Q).scale x)⁻¹) ^ 2) := by
  have h₁ : deriv (reissnerNordstrom M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    ReissnerNordstrom.deriv_profile_geometric M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    ReissnerNordstrom.deriv_deriv_profile_geometric M Q hr
  conv_lhs => rw [kretschmann_value (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr)
    ((ReissnerNordstrom.geometric M Q).contDiffAt_profile hr)]
  simp only [h₁, h₂]

/-- The time-time component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_tt (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x (Sum.inl 0) (Sum.inl 0) =
(2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom M Q).metricFn
      (radialCoord x) * radialCoord x * polarAngle x ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹
      * (-1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom
      M Q).metricFn (radialCoord x) * (radialCoord x)⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2
      * Q ^ 2 / radialCoord x ^ 3) * (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2
      * radialCoord x * ((reissnerNordstrom M Q).scale x)⁻¹ * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * (-1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2 * (radialCoord x)⁻¹
      * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (-1 / 2)
      + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) ^ 2 * (1 / 2)
      + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * (-3 / 4) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2 * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ ^ 2 * (1 / 4) + (reissnerNordstrom M Q).metricFn (radialCoord x)
      * radialCoord x ^ 2 * ((reissnerNordstrom M Q).scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom M Q).metricFn
      (radialCoord x) * radialCoord x ^ 4 * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (-1 / 2) + (reissnerNordstrom M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * polarAngle x * (polarAngle x)⁻¹
      * (1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) * (-4 * M / radialCoord x ^ 3 + 6
      * Q ^ 2 / radialCoord x ^ 4) * (1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2
      * radialCoord x * ((reissnerNordstrom M Q).scale x)⁻¹ * (radialCoord x)⁻¹ * (-1 / 2)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2 * radialCoord x * (radialCoord x)⁻¹
      * polarAngle x ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom M
      Q).metricFn (radialCoord x) ^ 2 * radialCoord x ^ 2 * ((reissnerNordstrom M Q).scale x)⁻¹
      * polarAngle x ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (-1 / 2)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2 * radialCoord x ^ 2
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2
      * (1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2 * ((reissnerNordstrom M
      Q).scale x)⁻¹ * (-1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * polarAngle x ^ 2 * (-1 / 2) + (reissnerNordstrom M
      Q).metricFn (radialCoord x) ^ 2 * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (-4
      * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (-1 / 4) + (reissnerNordstrom M
      Q).metricFn (radialCoord x) ^ 2 * polarAngle x ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹
      * (-1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 3 * ((reissnerNordstrom M
      Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x
      ^ 4) * (-1 / 4) := by
  have h₁ : deriv (reissnerNordstrom M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    ReissnerNordstrom.deriv_profile_geometric M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    ReissnerNordstrom.deriv_deriv_profile_geometric M Q hr
  conv_lhs => rw [einstein_tt (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr)]
  simp only [h₁, h₂]

/-- The `σσ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_sigmasigma (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 0) =
(-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (reissnerNordstrom M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + (-4
      * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (reissnerNordstrom M Q).metricFn
      (radialCoord x) ^ 2 * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ ^ 3 * (1 / 4)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * radialCoord x * ((reissnerNordstrom M Q).scale x)⁻¹ * (radialCoord x)⁻¹
      * (1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * radialCoord x * (radialCoord x)⁻¹ * polarAngle x ^ 2
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (-1 / 2) + (reissnerNordstrom M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * radialCoord x ^ 2
      * ((reissnerNordstrom M Q).scale x)⁻¹ * polarAngle x ^ 2 * ((reissnerNordstrom M Q).axialScale
      x)⁻¹ * (1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M
      Q).metricFn (radialCoord x))⁻¹ * radialCoord x ^ 2 * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2
      * (-1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M
      Q).metricFn (radialCoord x))⁻¹ * ((reissnerNordstrom M Q).scale x)⁻¹ * (1 / 2)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * polarAngle x ^ 2 * (1 / 2)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * polarAngle x ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ ^ 2 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * radialCoord x * ((reissnerNordstrom M Q).scale x)⁻¹ * (1 / 2) + (reissnerNordstrom M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (2
      * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (radialCoord x)⁻¹ * (1 / 2)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ ^ 3 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2 * (-1
      / 4) + ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (2 * M / radialCoord x ^ 2 - 2
      * Q ^ 2 / radialCoord x ^ 3) * radialCoord x * polarAngle x ^ 2 * ((reissnerNordstrom M
      Q).axialScale x)⁻¹ * (1 / 2) + ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (2 * M
      / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * (radialCoord x)⁻¹ * (-1 / 2)
      + ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * radialCoord x ^ 2
      * ((reissnerNordstrom M Q).scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹
      * ((reissnerNordstrom M Q).axialScale x)⁻¹
      * (-1 / 2) + ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * radialCoord x ^ 4
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2)
      + ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2
      * polarAngle x * (polarAngle x)⁻¹ * (-1 / 2) + ((reissnerNordstrom M Q).metricFn (radialCoord
      x))⁻¹ ^ 2 * (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2 * (1 / 4)
      - ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * polarAngle x ^ 2 := by
  have h₁ : deriv (reissnerNordstrom M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    ReissnerNordstrom.deriv_profile_geometric M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    ReissnerNordstrom.deriv_deriv_profile_geometric M Q hr
  conv_lhs => rw [einstein_sigmasigma (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr)]
  simp only [h₁, h₂]

/-- The `ττ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_tautau (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 1) =
-((2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x) + (2 * M
      / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x * (reissnerNordstrom M
      Q).metricFn (radialCoord x) * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).scale
      x)⁻¹ * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (1 / 2) + (2 * M / radialCoord x
      ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x * (reissnerNordstrom M Q).scale x
      * ((reissnerNordstrom M Q).scale x)⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) * radialCoord x * (reissnerNordstrom M Q).scale x * polarAngle x ^ 2
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) * (reissnerNordstrom M Q).metricFn (radialCoord x) * (radialCoord x)⁻¹
      * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (1
      / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2 * (reissnerNordstrom M
      Q).metricFn (radialCoord x) * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M
      Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) ^ 2 * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * (1 / 4) - radialCoord x * (reissnerNordstrom M Q).metricFn (radialCoord
      x) * (radialCoord x)⁻¹ + radialCoord x * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * (radialCoord x)⁻¹ * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).scale x)⁻¹
      * (1 / 2) + radialCoord x * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * (radialCoord x)⁻¹
      * (reissnerNordstrom M Q).scale x * polarAngle x ^ 2
      * ((reissnerNordstrom M Q).axialScale x)⁻¹
      * (-1 / 2) + radialCoord x ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).scale x)⁻¹ * polarAngle x ^ 2
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2)
      + radialCoord x ^ 2 * (reissnerNordstrom M
      Q).metricFn (radialCoord x) * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).scale
      x)⁻¹ ^ 2 * (-1 / 2) + radialCoord x ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom M Q).scale x)⁻¹ + radialCoord x ^ 2 * (reissnerNordstrom M Q).scale x
      * ((reissnerNordstrom M Q).scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (-1 / 2)
      + radialCoord x ^ 4 * (reissnerNordstrom M Q).scale x
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2)
      - (reissnerNordstrom M Q).metricFn (radialCoord x) + (reissnerNordstrom M Q).metricFn
      (radialCoord x) * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).scale x)⁻¹ * (1
      / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x) * (reissnerNordstrom M Q).scale x
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * polarAngle x ^ 2 * (1 / 2) + (reissnerNordstrom M
      Q).metricFn (radialCoord x) * (reissnerNordstrom M Q).scale x * polarAngle x ^ 2
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom M Q).metricFn
      (radialCoord x) * (reissnerNordstrom M Q).scale x * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (1 / 4)
      + (reissnerNordstrom M Q).metricFn (radialCoord x) ^ 2 * (reissnerNordstrom M Q).scale x
      * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-4 * M / radialCoord x ^ 3 + 6
      * Q ^ 2 / radialCoord x ^ 4) * (1 / 4) + (reissnerNordstrom M Q).scale x
      * ((reissnerNordstrom M
      Q).scale x)⁻¹ ^ 2 * polarAngle x * (polarAngle x)⁻¹ * (-1 / 2) + ((reissnerNordstrom M
      Q).scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹ := by
  have h₁ : deriv (reissnerNordstrom M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    ReissnerNordstrom.deriv_profile_geometric M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    ReissnerNordstrom.deriv_deriv_profile_geometric M Q hr
  conv_lhs => rw [einstein_tautau (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr)]
  simp only [h₁, h₂]

/-- The `φφ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_phiphi (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x (Sum.inr 2) (Sum.inr 2) =
-((2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x * polarAngle x ^ 2)
      + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * radialCoord x * polarAngle x ^ 2
      * (reissnerNordstrom M Q).axialScale x * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2)
      + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x
      * (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).scale x)⁻¹
      * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom M Q).axialScale x
      * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) * radialCoord x
      * ((reissnerNordstrom M Q).scale x)⁻¹ * (reissnerNordstrom M Q).axialScale x * (1 / 2)
      + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3)
      * (reissnerNordstrom M Q).metricFn
      (radialCoord x) * (radialCoord x)⁻¹ * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹
      * (reissnerNordstrom M Q).axialScale x * (1 / 2) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2
      / radialCoord x ^ 3) ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ ^ 2
      * (reissnerNordstrom M Q).axialScale
      x * (-1 / 4) + (2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3) ^ 2
      * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ * (reissnerNordstrom M Q).axialScale x
      * (1 / 4) + radialCoord x * polarAngle x ^ 2
      * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * (radialCoord x)⁻¹ + radialCoord x * polarAngle x ^ 2 * (reissnerNordstrom M Q).metricFn
      (radialCoord x) * (radialCoord x)⁻¹ * (reissnerNordstrom M Q).axialScale x
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (-1 / 2) + radialCoord x * (reissnerNordstrom M
      Q).metricFn (radialCoord x) * (radialCoord x)⁻¹ * ((reissnerNordstrom M Q).scale x)⁻¹
      * (reissnerNordstrom M Q).axialScale x * (1 / 2) + radialCoord x ^ 2 * polarAngle x
      * ((reissnerNordstrom M Q).scale x)⁻¹ * (polarAngle x)⁻¹ + radialCoord x ^ 2 * polarAngle x
      * ((reissnerNordstrom M Q).scale x)⁻¹ * (polarAngle x)⁻¹
      * (reissnerNordstrom M Q).axialScale x
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (-1 / 2) - radialCoord x ^ 2 * polarAngle x ^ 2
      * (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).scale x)⁻¹
      + radialCoord x ^ 2 * polarAngle x ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom M Q).scale x)⁻¹ * (reissnerNordstrom M Q).axialScale x
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2)
      + radialCoord x ^ 2 * (reissnerNordstrom M
      Q).metricFn (radialCoord x) * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * (reissnerNordstrom M
      Q).axialScale x * (-1 / 2) - radialCoord x ^ 4 * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2
      + radialCoord x ^ 4 * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * (reissnerNordstrom M
      Q).axialScale x * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2) + polarAngle x
      * ((reissnerNordstrom M Q).scale x)⁻¹ ^ 2 * (polarAngle x)⁻¹ * (reissnerNordstrom M
      Q).axialScale x * (-1 / 2) - polarAngle x ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord
      x) + polarAngle x ^ 2 * (reissnerNordstrom M Q).metricFn (radialCoord x) * ((reissnerNordstrom
      M Q).scale x)⁻¹ ^ 2 * (reissnerNordstrom M Q).axialScale x * (1 / 2) + polarAngle x ^ 2
      * (reissnerNordstrom M Q).metricFn (radialCoord x) * (reissnerNordstrom M Q).axialScale x
      * ((reissnerNordstrom M Q).axialScale x)⁻¹ * (1 / 2) + (reissnerNordstrom M Q).metricFn
      (radialCoord x) * ((reissnerNordstrom M Q).scale x)⁻¹ * (reissnerNordstrom M Q).axialScale x
      * (1 / 2) + (reissnerNordstrom M Q).metricFn (radialCoord x)
      * ((reissnerNordstrom M Q).metricFn
      (radialCoord x))⁻¹ * (-4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4)
      * (reissnerNordstrom M Q).axialScale x * (1 / 4)
      + (reissnerNordstrom M Q).metricFn (radialCoord
      x) ^ 2 * ((reissnerNordstrom M Q).metricFn (radialCoord x))⁻¹ ^ 2 * (-4 * M / radialCoord x
      ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4) * (reissnerNordstrom M Q).axialScale x * (1 / 4) := by
  have h₁ : deriv (reissnerNordstrom M Q).metricFn (radialCoord x) =
      2 * M / radialCoord x ^ 2 - 2 * Q ^ 2 / radialCoord x ^ 3 :=
    ReissnerNordstrom.deriv_profile_geometric M Q hr
  have h₂ : deriv (deriv (reissnerNordstrom M Q).metricFn) (radialCoord x) =
      -4 * M / radialCoord x ^ 3 + 6 * Q ^ 2 / radialCoord x ^ 4 :=
    ReissnerNordstrom.deriv_deriv_profile_geometric M Q hr
  conv_lhs => rw [einstein_phiphi (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr)]
  simp only [h₁, h₂]

/-- The `στ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_sigmatau (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 1) =
(polarAngle x)⁻¹ * radialCoord x * ((reissnerNordstrom M Q).scale x)⁻¹ - (polarAngle x)⁻¹
      * (radialCoord x)⁻¹ := by
  conv_lhs => rw [einstein_sigmatau (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_deriv_profile hr)]

/-- The `τσ` component of the Einstein tensor of the
Reissner–Nordström profile, written without any `deriv`. -/
lemma reissnerNordstrom_einstein_tausigma (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ (reissnerNordstrom M Q).regular) (hr : radialCoord x ≠ 0) :
    (reissnerNordstrom M Q).toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) =
(polarAngle x)⁻¹ * radialCoord x * ((reissnerNordstrom M Q).scale x)⁻¹ - (polarAngle x)⁻¹
      * (radialCoord x)⁻¹ := by
  conv_lhs => rw [einstein_tausigma (reissnerNordstrom M Q) x hx
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr).continuousAt
    ((ReissnerNordstrom.geometric M Q).eventually_differentiableAt_profile hr)
    ((ReissnerNordstrom.geometric M Q).differentiableAt_profile hr)]

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
