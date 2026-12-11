/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.EinsteinCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The Schwarzschild metric in the static spherical chart

The Schwarzschild profile `f(r) = 1 - 2M/r` as a member of the chart, with the derivatives that the
curvature lemmas ask for and the vanishing of its off-diagonal components.

## i. Overview

The chart of `Metrics/Spherical/Basic.lean` describes every metric of the form
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²` by its radial metric function `f`. The Schwarzschild
spacetime is the case `f(r) = 1 - 2M/r`, with `M` the mass, and it is the metric every computation
of the chart is checked against.

The curvature lemmas of the chart take the differentiability of `f` and of `deriv f` at the radius
as hypotheses, so a caller of those lemmas has to identify `deriv f` as a function before it can use
them. Section B does that once, for the Schwarzschild profile: it records the derivative
`f' = 2M/r²` and the differentiability of both `f` and `f'` away from the horizon. Section C then
applies the off-diagonal vanishing of `Metrics/Spherical/RicciCurv.lean` and
`Metrics/Spherical/EinsteinCurv.lean` to the Schwarzschild metric, and Section D records one
regular point, so that the hypotheses of those statements are visibly satisfiable.

The horizon `r = 2M` is excluded automatically, since `regular` asks for `f(r) ≠ 0`.

## ii. Key results

- `Metrics.Spherical.schwarzschild` : the profile `f(r) = 1 - 2M/r`.
- `Metrics.Spherical.schwarzschild_deriv` : `f' = 2M/r²` away from the horizon.
- `Metrics.Spherical.schwarzschild_deriv_differentiableAt` : `f'` is differentiable away from the
  horizon.
- `Metrics.Spherical.schwarzschild_ricciComp_eq_zero` : `Ric_{σν} = 0` for `σ ≠ ν`.
- `Metrics.Spherical.schwarzschild_einsteinComp_eq_zero` : `G_{σν} = 0` for `σ ≠ ν`.
- `Metrics.Spherical.schwarzschild_pointAt_mem_regular` : the point `r = 4M`, `θ = π/2` is regular.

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

The mass enters only through `2M/r`, so the horizon `r = 2M` is where the profile vanishes and the
chart of `regular` points ends.

-/

/-- The Schwarzschild metric `ds² = -(1 - 2M/r) dt² + (1 - 2M/r)⁻¹ dr² + r² dΩ²`, as the member
of the static spherical chart with radial metric function `f(r) = 1 - 2M/r`. -/
noncomputable def schwarzschild (M : ℝ) : StaticSphericalMetric where
  metricFn r := 1 - 2 * M / r

/-- The radial metric function of the Schwarzschild metric, written as `1 - 2 M r⁻¹`. -/
lemma schwarzschild_metricFn (M : ℝ) :
    (schwarzschild M).metricFn = fun r : ℝ => 1 - 2 * M * r⁻¹ := by
  funext r
  simp [schwarzschild, div_eq_mul_inv]

/-!

## B. Derivatives of the radial metric function

The curvature lemmas ask for `f`, `f'` and the differentiability of both at the radius. The profile
is a rational function away from `r = 0`, so all three follow from `r ≠ 0` alone.

-/

/-- The Schwarzschild profile has derivative `f' = 2M/r²` away from the horizon. -/
lemma schwarzschild_hasDerivAt (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschild M).metricFn (2 * M / r ^ 2) r := by
  rw [schwarzschild_metricFn]
  have h : HasDerivAt (fun s : ℝ => 1 - 2 * M * s⁻¹)
      (0 - (0 * r⁻¹ + 2 * M * -(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const (x := r) 1).sub
      ((hasDerivAt_const (x := r) (2 * M)).mul (hasDerivAt_inv hr))
  convert h using 1
  field_simp
  ring

/-- The Schwarzschild profile is differentiable away from the horizon. -/
lemma schwarzschild_differentiableAt (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (schwarzschild M).metricFn r :=
  (schwarzschild_hasDerivAt M hr).differentiableAt

/-- The derivative of the Schwarzschild profile is `f' = 2M/r²` away from the horizon, so callers
of the curvature lemmas need not identify `deriv` themselves. -/
lemma schwarzschild_deriv (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (schwarzschild M).metricFn r = 2 * M / r ^ 2 :=
  (schwarzschild_hasDerivAt M hr).deriv

/-- The derivative of the Schwarzschild profile is differentiable away from the horizon: this is
the `hf'` hypothesis of the curvature lemmas, discharged for the profile. -/
lemma schwarzschild_deriv_differentiableAt (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (schwarzschild M).metricFn) r := by
  have heq : deriv (schwarzschild M).metricFn =ᶠ[nhds r] fun s => (2 * M) * (s ^ 2)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [schwarzschild_deriv M hs, div_eq_mul_inv]
  have hinv : DifferentiableAt ℝ (fun s : ℝ => (s ^ 2)⁻¹) r :=
    (differentiableAt_pow 2).inv (pow_ne_zero 2 hr)
  exact ((differentiableAt_const (2 * M)).mul hinv).congr_of_eventuallyEq heq

/-- The Schwarzschild profile is differentiable on a neighbourhood of every point away from the
horizon. -/
lemma schwarzschild_eventually_differentiableAt (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (schwarzschild M).metricFn s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact schwarzschild_differentiableAt M hs

/-!

## C. The off-diagonal components

The chart is diagonal for every profile, so the vanishing of
`Metrics.Spherical.ricciComp_eq_zero_of_ne` and of
`Metrics.Spherical.einsteinComp_eq_zero_of_ne` needs nothing of the Schwarzschild profile beyond
the differentiability of Section B.

-/

/-- The off-diagonal Ricci components of the Schwarzschild metric vanish. -/
lemma schwarzschild_ricciComp_eq_zero (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (schwarzschild M)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (schwarzschild M)).ricciComp x σ ν = 0 :=
  ricciComp_eq_zero_of_ne (schwarzschild M) x hx
    (schwarzschild_differentiableAt M hx.1).continuousAt
    (schwarzschild_eventually_differentiableAt M hx.1)
    (schwarzschild_differentiableAt M hx.1) hx.2.1
    (schwarzschild_deriv_differentiableAt M hx.1) hσν

/-- The off-diagonal Einstein components of the Schwarzschild metric vanish. -/
lemma schwarzschild_einsteinComp_eq_zero (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (schwarzschild M)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (schwarzschild M)).einsteinComp x σ ν = 0 :=
  einsteinComp_eq_zero_of_ne (schwarzschild M) x hx
    (schwarzschild_differentiableAt M hx.1).continuousAt
    (schwarzschild_eventually_differentiableAt M hx.1)
    (schwarzschild_differentiableAt M hx.1) hx.2.1
    (schwarzschild_deriv_differentiableAt M hx.1) hσν

/-!

## D. A regular point

Section C is vacuous unless the regular chart is inhabited, so the point `r = 4M`, `θ = π/2` is
recorded. There the profile is `1/2`, away from the horizon.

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

/-- At `r = 4M` and `θ = π/2` the Schwarzschild chart is regular, so the off-diagonal statements of
Section C are not vacuous. -/
lemma schwarzschild_pointAt_mem_regular (M : ℝ) (hM : M ≠ 0) :
    pointAt (4 * M) (Real.pi / 2) ∈ regular (schwarzschild M) := by
  have hval : 2 * M / (4 * M) = 1 / 2 := by
    field_simp [hM]
    ring
  refine ⟨mul_ne_zero (by norm_num) hM, ?_, by simp⟩
  rw [radius_pointAt]
  simp [schwarzschild, hval]
  norm_num

end Metrics.Spherical

end GeneralRelativity
