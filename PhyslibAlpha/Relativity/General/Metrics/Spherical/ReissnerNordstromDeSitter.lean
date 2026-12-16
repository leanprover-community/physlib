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

# The Reissner–Nordström–de Sitter metric in the static spherical chart

One profile carrying mass, charge and cosmological constant, of which Schwarzschild,
Schwarzschild–de Sitter and Reissner–Nordström are slices.

## i. Overview

The static spherical chart takes one radial metric function. The spacetime carrying mass, charge
and a cosmological constant is the Reissner–Nordström–de Sitter (charged Kottler) metric, and the
three spacetimes that the chart's curvature files name — Schwarzschild, Schwarzschild–de Sitter and
Reissner–Nordström — are all slices of the same function

`f(r) = 1 - 2M/r + Q²/r² - Λr²/3`,

with `M` the mass, `Q` the charge and `Λ` the cosmological constant. This file states that profile
once and records the slices: setting `Q = 0` gives Schwarzschild–de Sitter, setting `Λ = 0` gives
Reissner–Nordström, and setting both gives Schwarzschild. Stating them as slices keeps one
derivative computation and one set of off-diagonal statements rather than three, and makes the sign
conventions comparable at a glance.

Section B records the derivative `f' = 2M/r² - 2Q²/r³ - 2Λr/3` and the differentiability of `f` and
of `f'` away from `r = 0`. Section C applies the off-diagonal vanishing of the chart, and Section D
records a regular point for nonpositive `Λ`, where the profile stays positive. Section E checks the
field equations: the mixed components are `G^t_t = G^r_r = -(Λ + Q²/r⁴)` and
`G^θ_θ = G^φ_φ = -Λ + Q²/r⁴`, a cosmological constant together with the stress-energy of a radial
electric field, so at `Q = 0` every component reduces to `G + Λg = 0`.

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
- `Metrics.Spherical.reissnerNordstromDeSitter_deriv_deriv` : `f'' = -4M/r³ + 6Q²/r⁴ - 2Λ/3`.
- `Metrics.Spherical.reissnerNordstromDeSitter_einstein_tt`, `_rr` :
  `G = -(Λ + Q²/r⁴) g` in the `t` and `r` components.
- `Metrics.Spherical.reissnerNordstromDeSitter_einstein_thetatheta`, `_phiphi` :
  `G = (-Λ + Q²/r⁴) g` in the two angular components; at `Q = 0` all four are `G + Λg = 0`.
- `Metrics.Spherical.reissnerNordstromDeSitter_einstein_mixed_*` : the same in mixed components,
  `G^t_t = G^r_r = -(Λ + Q²/r⁴)` and `G^θ_θ = G^φ_φ = -Λ + Q²/r⁴`.
- `Metrics.Spherical.reissnerNordstromDeSitter_einstein_mixed_*_lambda_zero`, `_flat_uncharged` :
  `G^t_t = -Q²/r⁴`, `G^θ_θ = Q²/r⁴` on the Reissner–Nordström slice and `0` on the Schwarzschild
  one.

## iii. Table of contents

- A. The metric and its slices
- B. Derivatives of the radial metric function
- C. The off-diagonal components
- D. A regular point
- E. The field equations: a cosmological constant and a radial electric field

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

/-- The Reissner–Nordström–de Sitter metric
`ds² = -f dt² + f⁻¹ dr² + r² dΩ²` with `f(r) = 1 - 2M/r + Q²/r² - Λr²/3`, the static spherical
metric carrying mass `M`, charge `Q` and cosmological constant `Λ`. -/
noncomputable def reissnerNordstromDeSitter (M Q Λ : ℝ) : StaticSphericalMetric where
  metricFn r := 1 - 2 * M / r + Q ^ 2 / r ^ 2 - Λ * r ^ 2 / 3

/-- The Schwarzschild–de Sitter (Kottler) metric
`ds² = -f dt² + f⁻¹ dr² + r² dΩ²` with `f(r) = 1 - 2M/r - Λr²/3`, the uncharged slice of the
Reissner–Nordström–de Sitter profile. -/
noncomputable def schwarzschildDeSitter (M Λ : ℝ) : StaticSphericalMetric where
  metricFn r := 1 - 2 * M / r - Λ * r ^ 2 / 3

/-- The radial metric function of the Reissner–Nordström–de Sitter metric, written with inverse
powers of the radius and the cosmological term in the same form. -/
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

/-- The Reissner–Nordström–de Sitter profile has derivative
`f' = 2M/r² - 2Q²/r³ - 2Λr/3` away from `r = 0`. -/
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
  have hval : 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 - 2 * Λ * r / 3 =
      (0 - (0 * r⁻¹ + 2 * M * -(r ^ 2)⁻¹)) + Q ^ 2 * (-(2 * r) / (r ^ 2) ^ 2) -
        Λ * (2 * r) * 3⁻¹ := by
    field_simp
    ring
  have hfun : (fun s : ℝ => 1 - 2 * M * s⁻¹ + Q ^ 2 * (s ^ 2)⁻¹ - Λ * s ^ 2 * 3⁻¹) =
      ((fun s : ℝ => 1 - 2 * M * s⁻¹) + fun s => Q ^ 2 * (s ^ 2)⁻¹) -
        fun s => Λ * s ^ 2 * 3⁻¹ := rfl
  rw [hfun, hval]
  exact h

/-- The Reissner–Nordström–de Sitter profile is differentiable away from `r = 0`. -/
lemma reissnerNordstromDeSitter_differentiableAt (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (reissnerNordstromDeSitter M Q Λ).metricFn r :=
  (reissnerNordstromDeSitter_hasDerivAt M Q Λ hr).differentiableAt

/-- The derivative of the Reissner–Nordström–de Sitter profile is
`f' = 2M/r² - 2Q²/r³ - 2Λr/3` away from `r = 0`, so callers of the curvature lemmas need not
identify `deriv` themselves. -/
lemma reissnerNordstromDeSitter_deriv (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (reissnerNordstromDeSitter M Q Λ).metricFn r =
      2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 - 2 * Λ * r / 3 :=
  (reissnerNordstromDeSitter_hasDerivAt M Q Λ hr).deriv

/-- The derivative of the Reissner–Nordström–de Sitter profile is differentiable away from
`r = 0`: this is the `hf'` hypothesis of the curvature lemmas, discharged for the profile. -/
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

/-- The Reissner–Nordström–de Sitter profile is differentiable on a neighbourhood of every point
away from `r = 0`. -/
lemma reissnerNordstromDeSitter_eventually_differentiableAt (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (reissnerNordstromDeSitter M Q Λ).metricFn s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact reissnerNordstromDeSitter_differentiableAt M Q Λ hs

/-- The second derivative of the Reissner–Nordström–de Sitter profile is
`f'' = -4M/r³ + 6Q²/r⁴ - 2Λ/3` away from `r = 0`. -/
lemma reissnerNordstromDeSitter_deriv_deriv (M Q Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (reissnerNordstromDeSitter M Q Λ).metricFn) r =
      -4 * M / r ^ 3 + 6 * Q ^ 2 / r ^ 4 - 2 * Λ / 3 := by
  have heq : deriv (reissnerNordstromDeSitter M Q Λ).metricFn =ᶠ[nhds r]
      fun s => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹ - 2 * Λ * s * 3⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [reissnerNordstromDeSitter_deriv M Q Λ hs, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  rw [heq.deriv_eq]
  have h₁ : HasDerivAt (fun s : ℝ => 2 * M * (s ^ 2)⁻¹)
      (2 * M * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    simpa using ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * M)
  have h₂ : HasDerivAt (fun s : ℝ => 2 * Q ^ 2 * (s ^ 3)⁻¹)
      (2 * Q ^ 2 * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r := by
    simpa using ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (2 * Q ^ 2)
  have h₃ : HasDerivAt (fun s : ℝ => 2 * Λ * s * 3⁻¹) (2 * Λ * 1 * 3⁻¹) r :=
    ((hasDerivAt_id r).const_mul (2 * Λ)).mul_const 3⁻¹
  have h := (h₁.sub h₂).sub h₃
  have hval : -4 * M / r ^ 3 + 6 * Q ^ 2 / r ^ 4 - 2 * Λ / 3 =
      2 * M * (-(2 * r) / (r ^ 2) ^ 2) - 2 * Q ^ 2 * (-(3 * r ^ 2) / (r ^ 3) ^ 2) -
        2 * Λ * 1 * 3⁻¹ := by
    field_simp
    ring
  have hfun : (fun s : ℝ => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹ - 2 * Λ * s * 3⁻¹) =
      ((fun s : ℝ => 2 * M * (s ^ 2)⁻¹) - fun s => 2 * Q ^ 2 * (s ^ 3)⁻¹) -
        fun s => 2 * Λ * s * 3⁻¹ := rfl
  rw [hfun, hval]
  exact h.deriv

/-!

## C. The off-diagonal components

The vanishing holds for every profile, so the Reissner–Nordström–de Sitter case needs nothing
beyond the differentiability of Section B.

-/

/-- The off-diagonal Ricci components of the Reissner–Nordström–de Sitter metric vanish. -/
lemma reissnerNordstromDeSitter_ricciComp_eq_zero (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).ricciComp x σ ν = 0 :=
  ricciComp_eq_zero_of_ne (reissnerNordstromDeSitter M Q Λ) x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hx.1).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hx.1)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hx.1) hx.2.1
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hx.1) hσν

/-- The off-diagonal Einstein components of the Reissner–Nordström–de Sitter metric vanish. -/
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

/-- At `r = 4M` and `θ = π/2` the Reissner–Nordström–de Sitter chart is regular whenever `M ≠ 0` and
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

/-!

## E. The field equations: a cosmological constant and a radial electric field

The profile solves `G^t_t = G^r_r = -(Λ + Q²/r⁴)` and `G^θ_θ = G^φ_φ = -Λ + Q²/r⁴`: a
cosmological constant together with the stress-energy of a radial electric field, whose mixed
components are `(-Q²/r⁴, -Q²/r⁴, Q²/r⁴, Q²/r⁴)`. In lower indices the constant enters every
component with the sign of `-Λ g` and the charge enters the two spatial angular components with the
opposite sign to `g`, which is why the `t` and `r` components read `-(Λ + Q²/r⁴) g` and the angular
ones read `(-Λ + Q²/r⁴) g`. Setting `Q = 0` leaves Einstein's equations with a cosmological
constant alone.

The profile has `G^r_r = G^t_t` and `G^φ_φ = G^θ_θ`, so only its `t` and `θ` mixed components are
stated in the two slices below: at `Λ = 0` the charge is the whole source, and at `Q = Λ = 0` the
Schwarzschild slice is vacuum.

-/

/-- `G_{tt} = -(Λ + Q²/r⁴) g_{tt}` for the Reissner–Nordström–de Sitter profile. -/
lemma reissnerNordstromDeSitter_einstein_tt (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
        (Sum.inl 0) (Sum.inl 0) =
      -(Λ + Q ^ 2 / (radius x) ^ 4) *
        gComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inl 0) (Sum.inl 0) := by
  have hr : radius x ≠ 0 := hx.1
  have hf0 : (reissnerNordstromDeSitter M Q Λ).metricFn (radius x) ≠ 0 := hx.2.1
  rw [einstein_tt _ x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hr)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr) hf0
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hr),
    gComp_tt, reissnerNordstromDeSitter_deriv M Q Λ hr]
  simp only [reissnerNordstromDeSitter]
  field_simp [hr]
  ring

/-- `G_{rr} = -(Λ + Q²/r⁴) g_{rr}` for the Reissner–Nordström–de Sitter profile. -/
lemma reissnerNordstromDeSitter_einstein_rr (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
        (Sum.inr 0) (Sum.inr 0) =
      -(Λ + Q ^ 2 / (radius x) ^ 4) *
        gComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inr 0) (Sum.inr 0) := by
  have hr : radius x ≠ 0 := hx.1
  have hf0 : (reissnerNordstromDeSitter M Q Λ).metricFn (radius x) ≠ 0 := hx.2.1
  rw [einstein_rr _ x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hr)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr) hf0
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hr),
    gComp_rr, reissnerNordstromDeSitter_deriv M Q Λ hr]
  simp only [reissnerNordstromDeSitter]
  field_simp [hr, hf0]
  ring

/-- `G_{θθ} = (-Λ + Q²/r⁴) g_{θθ}` for the Reissner–Nordström–de Sitter profile. -/
lemma reissnerNordstromDeSitter_einstein_thetatheta (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
        (Sum.inr 1) (Sum.inr 1) =
      (-Λ + Q ^ 2 / (radius x) ^ 4) *
        gComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inr 1) (Sum.inr 1) := by
  have hr : radius x ≠ 0 := hx.1
  have hf0 : (reissnerNordstromDeSitter M Q Λ).metricFn (radius x) ≠ 0 := hx.2.1
  rw [einstein_thetatheta _ x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hr)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr) hf0
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hr),
    gComp_thetatheta, reissnerNordstromDeSitter_deriv M Q Λ hr,
    reissnerNordstromDeSitter_deriv_deriv M Q Λ hr]
  field_simp [hr]
  ring

/-- `G_{φφ} = (-Λ + Q²/r⁴) g_{φφ}` for the Reissner–Nordström–de Sitter profile. -/
lemma reissnerNordstromDeSitter_einstein_phiphi (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
        (Sum.inr 2) (Sum.inr 2) =
      (-Λ + Q ^ 2 / (radius x) ^ 4) *
        gComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inr 2) (Sum.inr 2) := by
  have hr : radius x ≠ 0 := hx.1
  have hf0 : (reissnerNordstromDeSitter M Q Λ).metricFn (radius x) ≠ 0 := hx.2.1
  rw [einstein_phiphi _ x hx
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr).continuousAt
    (reissnerNordstromDeSitter_eventually_differentiableAt M Q Λ hr)
    (reissnerNordstromDeSitter_differentiableAt M Q Λ hr) hf0
    (reissnerNordstromDeSitter_deriv_differentiableAt M Q Λ hr),
    gComp_phiphi, reissnerNordstromDeSitter_deriv M Q Λ hr,
    reissnerNordstromDeSitter_deriv_deriv M Q Λ hr]
  field_simp [hr, hx.2.2]
  ring_nf

/-- The mixed component `G^t_t = -(Λ + Q²/r⁴)`: the metric is diagonal, so raising the index
multiplies by the single inverse-metric entry. -/
lemma reissnerNordstromDeSitter_einstein_mixed_tt (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    ginvComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inl 0) (Sum.inl 0) *
        (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
          (Sum.inl 0) (Sum.inl 0) =
      -(Λ + Q ^ 2 / (radius x) ^ 4) := by
  have hf0 : (reissnerNordstromDeSitter M Q Λ).metricFn (radius x) ≠ 0 := hx.2.1
  rw [ginvComp_tt, reissnerNordstromDeSitter_einstein_tt M Q Λ x hx, gComp_tt]
  field_simp [hf0]

/-- The mixed component `G^r_r = -(Λ + Q²/r⁴)`. -/
lemma reissnerNordstromDeSitter_einstein_mixed_rr (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    ginvComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inr 0) (Sum.inr 0) *
        (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
          (Sum.inr 0) (Sum.inr 0) =
      -(Λ + Q ^ 2 / (radius x) ^ 4) := by
  have hr : radius x ≠ 0 := hx.1
  have hf0 : (reissnerNordstromDeSitter M Q Λ).metricFn (radius x) ≠ 0 := hx.2.1
  rw [ginvComp_rr, reissnerNordstromDeSitter_einstein_rr M Q Λ x hx, gComp_rr]
  field_simp [hr, hf0]

/-- The mixed component `G^θ_θ = -Λ + Q²/r⁴`. -/
lemma reissnerNordstromDeSitter_einstein_mixed_thetatheta (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    ginvComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inr 1) (Sum.inr 1) *
        (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
          (Sum.inr 1) (Sum.inr 1) =
      -Λ + Q ^ 2 / (radius x) ^ 4 := by
  have hr : radius x ≠ 0 := hx.1
  rw [ginvComp_thetatheta, reissnerNordstromDeSitter_einstein_thetatheta M Q Λ x hx,
    gComp_thetatheta]
  field_simp [hr]

/-- The mixed component `G^φ_φ = -Λ + Q²/r⁴`. -/
lemma reissnerNordstromDeSitter_einstein_mixed_phiphi (M Q Λ : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q Λ)) :
    ginvComp (reissnerNordstromDeSitter M Q Λ) x (Sum.inr 2) (Sum.inr 2) *
        (toCoordinateMetric (reissnerNordstromDeSitter M Q Λ)).einsteinComp x
          (Sum.inr 2) (Sum.inr 2) =
      -Λ + Q ^ 2 / (radius x) ^ 4 := by
  have hr : radius x ≠ 0 := hx.1
  have hsin : Real.sin (polar x) ≠ 0 := hx.2.2
  rw [ginvComp_phiphi, reissnerNordstromDeSitter_einstein_phiphi M Q Λ x hx, gComp_phiphi]
  field_simp [hr, hsin]

/-- `G^t_t = -Q²/r⁴` on the Reissner–Nordström slice. -/
lemma reissnerNordstromDeSitter_einstein_mixed_tt_lambda_zero (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q 0)) :
    ginvComp (reissnerNordstromDeSitter M Q 0) x (Sum.inl 0) (Sum.inl 0) *
        (toCoordinateMetric (reissnerNordstromDeSitter M Q 0)).einsteinComp x
          (Sum.inl 0) (Sum.inl 0) =
      -(Q ^ 2 / (radius x) ^ 4) := by
  rw [reissnerNordstromDeSitter_einstein_mixed_tt M Q 0 x hx]
  ring

/-- `G^θ_θ = Q²/r⁴` on the Reissner–Nordström slice. -/
lemma reissnerNordstromDeSitter_einstein_mixed_thetatheta_lambda_zero (M Q : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M Q 0)) :
    ginvComp (reissnerNordstromDeSitter M Q 0) x (Sum.inr 1) (Sum.inr 1) *
        (toCoordinateMetric (reissnerNordstromDeSitter M Q 0)).einsteinComp x
          (Sum.inr 1) (Sum.inr 1) =
      Q ^ 2 / (radius x) ^ 4 := by
  rw [reissnerNordstromDeSitter_einstein_mixed_thetatheta M Q 0 x hx]
  ring

/-- `G^t_t = 0` on the Schwarzschild slice: the vacuum `t` component. -/
lemma reissnerNordstromDeSitter_einstein_mixed_tt_flat_uncharged (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (reissnerNordstromDeSitter M 0 0)) :
    ginvComp (reissnerNordstromDeSitter M 0 0) x (Sum.inl 0) (Sum.inl 0) *
        (toCoordinateMetric (reissnerNordstromDeSitter M 0 0)).einsteinComp x
          (Sum.inl 0) (Sum.inl 0) =
      0 := by
  rw [reissnerNordstromDeSitter_einstein_mixed_tt M 0 0 x hx]
  norm_num

/-- `G^θ_θ = 0` on the Schwarzschild slice: the vacuum angular component. -/
lemma reissnerNordstromDeSitter_einstein_mixed_thetatheta_flat_uncharged (M : ℝ)
    (x : SpaceTime 3) (hx : x ∈ regular (reissnerNordstromDeSitter M 0 0)) :
    ginvComp (reissnerNordstromDeSitter M 0 0) x (Sum.inr 1) (Sum.inr 1) *
        (toCoordinateMetric (reissnerNordstromDeSitter M 0 0)).einsteinComp x
          (Sum.inr 1) (Sum.inr 1) =
      0 := by
  rw [reissnerNordstromDeSitter_einstein_mixed_thetatheta M 0 0 x hx]
  norm_num

end Metrics.Spherical

end GeneralRelativity
