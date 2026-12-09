/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Schwarzschild
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The Reissner–Nordström metric in the static spherical chart

The profile `f(r) = 1 - 2M/r + Q²/r²` as a member of the chart, with the derivatives that the
curvature lemmas ask for and the vanishing of its off-diagonal components.

## i. Overview

The Reissner–Nordström spacetime describes a charged mass: the static spherical chart with radial
metric function `f(r) = 1 - 2M/r + Q²/r²`, where `M` is the mass and `Q` the electric charge in
geometric units. Setting `Q = 0` recovers the Schwarzschild profile of
`Metrics/Spherical/Schwarzschild.lean`, and the term `Q²/r²` is the only difference in the
curvature.

Section B records the derivative `f' = 2M/r² - 2Q²/r³` and the differentiability of `f` and of
`f'` away from the horizon, so that the curvature lemmas of the chart apply without a caller
identifying `deriv` itself. Section C applies the off-diagonal vanishing of
`Metrics/Spherical/RicciCurv.lean` and `Metrics/Spherical/EinsteinCurv.lean`, and Section D records
one regular point.

The horizons are the roots of `r² - 2Mr + Q² = 0`, which the chart excludes automatically through
`f(r) ≠ 0`.

## ii. Key results

- `Metrics.Spherical.reissnerNordstrom` : the profile `f(r) = 1 - 2M/r + Q²/r²`.
- `Metrics.Spherical.reissnerNordstrom_deriv` : `f' = 2M/r² - 2Q²/r³` away from `r = 0`.
- `Metrics.Spherical.reissnerNordstrom_deriv_differentiableAt` : `f'` is differentiable away from
  `r = 0`.
- `Metrics.Spherical.reissnerNordstrom_ricciComp_eq_zero` : `Ric_{σν} = 0` for `σ ≠ ν`.
- `Metrics.Spherical.reissnerNordstrom_einsteinComp_eq_zero` : `G_{σν} = 0` for `σ ≠ ν`.
- `Metrics.Spherical.reissnerNordstrom_pointAt_mem_regular` : `r = 4M` and `θ = π/2` is regular.

## iii. Table of contents

- A. The metric
- B. Derivatives of the radial metric function
- C. The off-diagonal components
- D. A regular point

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 31 (Sec. 31.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. The metric

The charge enters through `Q²/r²`, so the profile agrees with Schwarzschild exactly when `Q = 0`.

-/

/-- The Reissner–Nordström metric
`ds² = -(1 - 2M/r + Q²/r²) dt² + (1 - 2M/r + Q²/r²)⁻¹ dr² + r² dΩ²`, as the member of the static
spherical chart with radial metric function `f(r) = 1 - 2M/r + Q²/r²`. -/
noncomputable def reissnerNordstrom (M Q : ℝ) : StaticSphericalMetric where
  metricFn r := 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- The radial metric function of the Reissner–Nordström metric, written with inverse powers. -/
lemma reissnerNordstrom_metricFn (M Q : ℝ) :
    (reissnerNordstrom M Q).metricFn = fun r : ℝ => 1 - 2 * M * r⁻¹ + Q ^ 2 * (r ^ 2)⁻¹ := by
  funext r
  simp [reissnerNordstrom, div_eq_mul_inv]

/-!

## B. Derivatives of the radial metric function

The profile is a sum of inverse powers of the radius, so `f`, `f'` and the differentiability of both
follow from `r ≠ 0` alone.

-/

/-- The Reissner–Nordström profile has derivative `f' = 2M/r² - 2Q²/r³` away from `r = 0`. -/
lemma reissnerNordstrom_hasDerivAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (reissnerNordstrom M Q).metricFn (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3) r := by
  rw [reissnerNordstrom_metricFn]
  have h₁ : HasDerivAt (fun s : ℝ => 1 - 2 * M * s⁻¹)
      (0 - (0 * r⁻¹ + 2 * M * -(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const (x := r) 1).sub
      ((hasDerivAt_const (x := r) (2 * M)).mul (hasDerivAt_inv hr))
  have h₂ : HasDerivAt (fun s : ℝ => Q ^ 2 * (s ^ 2)⁻¹)
      (Q ^ 2 * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (hp.inv (pow_ne_zero 2 hr)).const_mul (Q ^ 2)
  have h := h₁.add h₂
  convert h using 1
  field_simp
  ring

/-- The Reissner–Nordström profile is differentiable away from `r = 0`. -/
lemma reissnerNordstrom_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (reissnerNordstrom M Q).metricFn r :=
  (reissnerNordstrom_hasDerivAt M Q hr).differentiableAt

/-- The derivative of the Reissner–Nordström profile is `f' = 2M/r² - 2Q²/r³` away from `r = 0`,
so callers of the curvature lemmas need not identify `deriv` themselves. -/
lemma reissnerNordstrom_deriv (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (reissnerNordstrom M Q).metricFn r = 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 :=
  (reissnerNordstrom_hasDerivAt M Q hr).deriv

/-- The derivative of the Reissner–Nordström profile is differentiable away from `r = 0`: this is
the `hf'` hypothesis of the curvature lemmas, discharged for the profile. -/
lemma reissnerNordstrom_deriv_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (reissnerNordstrom M Q).metricFn) r := by
  have heq : deriv (reissnerNordstrom M Q).metricFn =ᶠ[nhds r]
      fun s => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [reissnerNordstrom_deriv M Q hs, div_eq_mul_inv, div_eq_mul_inv]
  have h₂ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 2)⁻¹) r :=
    (differentiableAt_pow 2).inv (pow_ne_zero 2 hr)
  have h₃ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 3)⁻¹) r :=
    (differentiableAt_pow 3).inv (pow_ne_zero 3 hr)
  exact (((differentiableAt_const (2 * M)).mul h₂).sub
    ((differentiableAt_const (2 * Q ^ 2)).mul h₃)).congr_of_eventuallyEq heq

/-- The Reissner–Nordström profile is differentiable on a neighbourhood of every point away from
`r = 0`. -/
lemma reissnerNordstrom_eventually_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (reissnerNordstrom M Q).metricFn s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact reissnerNordstrom_differentiableAt M Q hs

/-!

## C. The off-diagonal components

The vanishing holds for every profile, so the Reissner–Nordström case needs nothing beyond the
differentiability of Section B.

-/

/-- The off-diagonal Ricci components of the Reissner–Nordström metric vanish. -/
lemma reissnerNordstrom_ricciComp_eq_zero (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstrom M Q)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (reissnerNordstrom M Q)).ricciComp x σ ν = 0 :=
  ricciComp_eq_zero_of_ne (reissnerNordstrom M Q) x hx
    (reissnerNordstrom_differentiableAt M Q hx.1).continuousAt
    (reissnerNordstrom_eventually_differentiableAt M Q hx.1)
    (reissnerNordstrom_differentiableAt M Q hx.1) hx.2.1
    (reissnerNordstrom_deriv_differentiableAt M Q hx.1) hσν

/-- The off-diagonal Einstein components of the Reissner–Nordström metric vanish. -/
lemma reissnerNordstrom_einsteinComp_eq_zero (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstrom M Q)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (reissnerNordstrom M Q)).einsteinComp x σ ν = 0 :=
  einsteinComp_eq_zero_of_ne (reissnerNordstrom M Q) x hx
    (reissnerNordstrom_differentiableAt M Q hx.1).continuousAt
    (reissnerNordstrom_eventually_differentiableAt M Q hx.1)
    (reissnerNordstrom_differentiableAt M Q hx.1) hx.2.1
    (reissnerNordstrom_deriv_differentiableAt M Q hx.1) hσν

/-!

## D. A regular point

The point `r = 4M`, `θ = π/2` is outside the outer horizon, where the profile is
`1/2 + Q²/(16M²)`, so the statements of Section C are not vacuous.

-/

/-- At `r = 4M` and `θ = π/2` the Reissner–Nordström chart is regular, so the off-diagonal
statements of Section C are not vacuous. -/
lemma reissnerNordstrom_pointAt_mem_regular (M Q : ℝ) (hM : M ≠ 0) :
    pointAt (4 * M) (Real.pi / 2) ∈ regular (reissnerNordstrom M Q) := by
  have hval : 1 - 2 * M / (4 * M) + Q ^ 2 / (4 * M) ^ 2 = 1 / 2 + Q ^ 2 / (16 * M ^ 2) := by
    field_simp [hM]
    ring
  refine ⟨mul_ne_zero (by norm_num) hM, ?_, by simp⟩
  rw [radius_pointAt]
  simp only [reissnerNordstrom, hval]
  have hq : 0 ≤ Q ^ 2 / (16 * M ^ 2) := by positivity
  positivity

end Metrics.Spherical

end GeneralRelativity
