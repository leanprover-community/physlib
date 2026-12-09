/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.ReissnerNordstrom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The charged de Sitter metric in the static spherical chart

One profile carrying mass, charge and cosmological constant, of which Schwarzschild,
Schwarzschild–de Sitter and Reissner–Nordström are slices.

## i. Overview

The static spherical chart takes one radial metric function. The three spacetimes that the chart's
curvature files name — Schwarzschild, Schwarzschild–de Sitter (Kottler) and Reissner–Nordström — are
all slices of the same function

`f(r) = 1 - 2M/r + Q²/r² - Λr²/3`,

with `M` the mass, `Q` the charge and `Λ` the cosmological constant. This file states that profile
once and records the slices: setting `Q = 0` gives Schwarzschild–de Sitter, setting `Λ = 0` gives
Reissner–Nordström, and setting both gives Schwarzschild. Stating them as slices keeps one derivative
computation and one set of off-diagonal statements rather than three, and makes the sign conventions
comparable at a glance.

Section B records the derivative `f' = 2M/r² - 2Q²/r³ - 2Λr/3` and the differentiability of `f` and
of `f'` away from `r = 0`. Section C applies the off-diagonal vanishing of the chart, and Section D
records a regular point for nonpositive `Λ`, where the profile stays positive.

## ii. Key results

- `Metrics.Spherical.reissnerNordstromDeSitter` : `f(r) = 1 - 2M/r + Q²/r² - Λr²/3`.
- `Metrics.Spherical.schwarzschildDeSitter` : the slice `Q = 0`, `f(r) = 1 - 2M/r - Λr²/3`.
- `Metrics.Spherical.reissnerNordstromDeSitter_charge_zero` : the slice `Q = 0` is
  Schwarzschild–de Sitter.
- `Metrics.Spherical.reissnerNordstromDeSitter_lambda_zero` : the slice `Λ = 0` is
  Reissner–Nordström.
- `Metrics.Spherical.reissnerNordstromDeSitter_flat_uncharged` : the slice `Q = Λ = 0` is
  Schwarzschild.
- `Metrics.Spherical.reissnerNordstromDeSitter_deriv` : `f' = 2M/r² - 2Q²/r³ - 2Λr/3`.
- `Metrics.Spherical.reissnerNordstromDeSitter_einsteinComp_eq_zero` : `G_{σν} = 0` for `σ ≠ ν`.

## iii. Table of contents

- A. The metric and its slices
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

## A. The metric and its slices

Each parameter enters through one term, so each slice is a matter of setting a parameter to zero.

-/

/-- The charged de Sitter metric
`ds² = -f dt² + f⁻¹ dr² + r² dΩ²` with `f(r) = 1 - 2M/r + Q²/r² - Λr²/3`, the static spherical
metric carrying mass `M`, charge `Q` and cosmological constant `Λ`. -/
noncomputable def reissnerNordstromDeSitter (M Q Λ : ℝ) : StaticSphericalMetric where
  metricFn r := 1 - 2 * M / r + Q ^ 2 / r ^ 2 - Λ * r ^ 2 / 3

/-- The Schwarzschild–de Sitter (Kottler) metric
`ds² = -f dt² + f⁻¹ dr² + r² dΩ²` with `f(r) = 1 - 2M/r - Λr²/3`, the uncharged slice of the
charged de Sitter profile. -/
noncomputable def schwarzschildDeSitter (M Λ : ℝ) : StaticSphericalMetric where
  metricFn r := 1 - 2 * M / r - Λ * r ^ 2 / 3

/-- The radial metric function of the charged de Sitter metric, written with inverse powers of the
radius and the cosmological term in the same form. -/
lemma reissnerNordstromDeSitter_metricFn (M Q Λ : ℝ) :
    (reissnerNordstromDeSitter M Q Λ).metricFn =
      fun r : ℝ => 1 - 2 * M * r⁻¹ + Q ^ 2 * (r ^ 2)⁻¹ - Λ * r ^ 2 * 3⁻¹ := by
  funext r
  simp [reissnerNordstromDeSitter, div_eq_mul_inv]

/-- Setting the charge to zero leaves the Schwarzschild–de Sitter profile. -/
lemma reissnerNordstromDeSitter_charge_zero (M Λ : ℝ) :
    (reissnerNordstromDeSitter M 0 Λ).metricFn = (schwarzschildDeSitter M Λ).metricFn := by
  funext r
  simp [reissnerNordstromDeSitter, schwarzschildDeSitter]

/-- Setting the cosmological constant to zero leaves the Reissner–Nordström profile. -/
lemma reissnerNordstromDeSitter_lambda_zero (M Q : ℝ) :
    (reissnerNordstromDeSitter M Q 0).metricFn = (reissnerNordstrom M Q).metricFn := by
  funext r
  simp [reissnerNordstromDeSitter, reissnerNordstrom]

/-- Setting both the charge and the cosmological constant to zero leaves the Schwarzschild
profile. -/
lemma reissnerNordstromDeSitter_flat_uncharged (M : ℝ) :
    (reissnerNordstromDeSitter M 0 0).metricFn = (schwarzschild M).metricFn := by
  funext r
  simp [reissnerNordstromDeSitter, schwarzschild]

/-- Setting the cosmological constant to zero in the uncharged slice leaves the Schwarzschild
profile. -/
lemma schwarzschildDeSitter_lambda_zero (M : ℝ) :
    (schwarzschildDeSitter M 0).metricFn = (schwarzschild M).metricFn := by
  funext r
  simp [schwarzschildDeSitter, schwarzschild]

/-!

## B. Derivatives of the radial metric function

The profile is a sum of inverse powers of the radius and one square, so `f`, `f'` and the
differentiability of both follow from `r ≠ 0` alone.

-/

/-- The charged de Sitter profile has derivative `f' = 2M/r² - 2Q²/r³ - 2Λr/3` away from `r = 0`. -/
lemma reissnerNordstromDeSitter_hasDerivAt (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (reissnerNordstromDeSitter M Q Λ).metricFn
      (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 - 2 * Λ * r / 3) r := by
  rw [reissnerNordstromDeSitter_metricFn]
  have h₁ : HasDerivAt (fun s : ℝ => 1 - 2 * M * s⁻¹)
      (0 - (0 * r⁻¹ + 2 * M * -(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const (x := r) 1).sub
      ((hasDerivAt_const (x := r) (2 * M)).mul (hasDerivAt_inv hr))
  have h₂ : HasDerivAt (fun s : ℝ => Q ^ 2 * (s ^ 2)⁻¹)
      (Q ^ 2 * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (hp.inv (pow_ne_zero 2 hr)).const_mul (Q ^ 2)
  have h₃ : HasDerivAt (fun s : ℝ => Λ * s ^ 2 * 3⁻¹) (Λ * (2 * r) * 3⁻¹) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul Λ).mul_const 3⁻¹
  have h := (h₁.add h₂).sub h₃
  convert h using 1
  field_simp
  ring

/-- The charged de Sitter profile is differentiable away from `r = 0`. -/
lemma reissnerNordstromDeSitter_differentiableAt (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (reissnerNordstromDeSitter M Q Λ).metricFn r :=
  (reissnerNordstromDeSitter_hasDerivAt M Q Λ hr).differentiableAt

/-- The derivative of the charged de Sitter profile is `f' = 2M/r² - 2Q²/r³ - 2Λr/3` away from
`r = 0`, so callers of the curvature lemmas need not identify `deriv` themselves. -/
lemma reissnerNordstromDeSitter_deriv (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (reissnerNordstromDeSitter M Q Λ).metricFn r =
      2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 - 2 * Λ * r / 3 :=
  (reissnerNordstromDeSitter_hasDerivAt M Q Λ hr).deriv

/-- The derivative of the charged de Sitter profile is differentiable away from `r = 0`: this is
the `hf'` hypothesis of the curvature lemmas, discharged for the profile. -/
lemma reissnerNordstromDeSitter_deriv_differentiableAt (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (reissnerNordstromDeSitter M Q Λ).metricFn) r := by
  have heq : deriv (reissnerNordstromDeSitter M Q Λ).metricFn =ᶠ[nhds r]
      fun s => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹ - 2 * Λ * s * 3⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [reissnerNordstromDeSitter_deriv M Q Λ hs, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have h₂ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 2)⁻¹) r :=
    (differentiableAt_pow 2).inv (pow_ne_zero 2 hr)
  have h₃ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 3)⁻¹) r :=
    (differentiableAt_pow 3).inv (pow_ne_zero 3 hr)
  have hlin : DifferentiableAt ℝ (fun s : ℝ => s) r := differentiableAt_id
  exact ((((differentiableAt_const (2 * M)).mul h₂).sub
    ((differentiableAt_const (2 * Q ^ 2)).mul h₃)).sub
    (((differentiableAt_const (2 * Λ)).mul hlin).mul_const 3⁻¹)).congr_of_eventuallyEq heq

/-- The charged de Sitter profile is differentiable on a neighbourhood of every point away from
`r = 0`. -/
lemma reissnerNordstromDeSitter_eventually_differentiableAt (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (reissnerNordstromDeSitter M Q Λ).metricFn s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact reissnerNordstromDeSitter_differentiableAt M Q Λ hs

/-!

## C. The off-diagonal components

The vanishing holds for every profile, so the charged de Sitter case needs nothing beyond the
differentiability of Section B.

-/

/-- The off-diagonal Ricci components of the charged de Sitter metric vanish. -/
lemma reissnerNordstromDeSitter_ricciComp_eq_zero (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).ricciComp x σ ν = 0 :=
  ricciComp_eq_zero_of_ne (reissnerNordstromDeSitter M Q Λ) x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hx.1).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hx.1)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hx.1) hx.2.1
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hx.1) hσν

/-- The off-diagonal Einstein components of the charged de Sitter metric vanish. -/
lemma reissnerNordstromDeSitter_einsteinComp_eq_zero (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x σ ν = 0 :=
  einsteinComp_eq_zero_of_ne (reissnerNordstromDeSitter M Q Λ) x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hx.1).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hx.1)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hx.1) hx.2.1
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hx.1) hσν

/-!

## D. A regular point

For nonpositive `Λ` the cosmological term does not decrease the profile at `r = 4M`, where it is
`1/2 + Q²/(16M²) - 16ΛM²/3 > 0`, so the chart is regular there and Section C is not vacuous.

-/

/-- At `r = 4M` and `θ = π/2` the charged de Sitter chart is regular whenever `M ≠ 0` and
`Λ ≤ 0`. -/
lemma reissnerNordstromDeSitter_pointAt_mem_regular (M Q Λ : ℝ) (hM : M ≠ 0) (hΛ : Λ ≤ 0) :
    pointAt (4 * M) (Real.pi / 2) ∈ regular (reissnerNordstromDeSitter M Q Λ) := by
  refine ⟨mul_ne_zero (by norm_num) hM, ?_, by simp⟩
  rw [radius_pointAt]
  simp only [reissnerNordstromDeSitter]
  have hq : 0 ≤ Q ^ 2 / (4 * M) ^ 2 := by positivity
  have hl : 0 ≤ -Λ * (4 * M) ^ 2 / 3 := by
    have : -Λ * (4 * M) ^ 2 ≥ 0 := by nlinarith [sq_nonneg (4 * M)]
    nlinarith
  have hhalf : 1 - 2 * M / (4 * M) = 1 / 2 := by
    field_simp
    ring
  rw [hhalf]
  linarith

end Metrics.Spherical

end GeneralRelativity
