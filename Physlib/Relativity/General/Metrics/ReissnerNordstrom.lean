/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import Physlib.Relativity.SpeedOfLight

/-!

# The Reissner–Nordström radial profile

The Reissner–Nordström parameter structure, its radial metric function, and its derivatives.

## i. Overview

The Reissner–Nordström spacetime describes the gravitational field outside a static, spherically
symmetric body of mass `M` and electric charge `Q` (in Gaussian units). Its radial metric function
is `f(r) = 1 - r_s / r + r_Q² / r²`, where `r_s = 2GM / c²` is the Schwarzschild radius,
`r_Q² = GQ² / c⁴` is the squared charge length scale, `G` is Newton's gravitational constant, and
`c` is the speed of light.

This file packages the physical parameters into `Metrics.ReissnerNordstrom`, defines the radial
metric function and its two characteristic length scales, establishes basic physical properties
(the Schwarzschild limit at zero charge, the quadratic horizon equation, and asymptotic flatness
at spatial infinity), and proves the radial derivative and regularity identities away from `r = 0`.
Setting `G = 1` and `c = 1` recovers the standard geometric-units form
`f(r) = 1 - 2M / r + Q² / r²`.

## ii. Key results

- `Metrics.ReissnerNordstrom` : the physical parameters `(M, Q, G, c)` of a Reissner–Nordström
  spacetime.
- `Metrics.ReissnerNordstrom.profile` : the radial metric function
  `f(r) = 1 - 2GM / (c²r) + GQ² / (c⁴r²)`.
- `Metrics.ReissnerNordstrom.profile_charge_zero` : setting the charge to zero recovers the
  Schwarzschild radial profile.
- `Metrics.ReissnerNordstrom.profile_eq_zero_iff` : away from the origin, the horizons are the
  roots of `r² - r_s r + r_Q² = 0`.
- `Metrics.ReissnerNordstrom.tendsto_profile_atTop` : asymptotic flatness, `f(r) → 1` as `r → ∞`.
- `Metrics.ReissnerNordstrom.deriv_profile` : the first radial derivative of `f` away from `r = 0`.
- `Metrics.ReissnerNordstrom.deriv_deriv_profile` : the second radial derivative of `f` away from
  `r = 0`.
- `Metrics.ReissnerNordstrom.differentiableAt_deriv_profile` : `f'` is differentiable away from
  `r = 0`.
- `Metrics.ReissnerNordstrom.contDiffAt_profile` : `f` is `C²` away from `r = 0`.

## iii. Table of contents

- A. The Reissner–Nordström parameters and profile
- B. Physical properties
- C. Derivatives of the radial metric function
- D. Geometric units

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 31 (Sec. 31.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

/-!

## A. The Reissner–Nordström parameters and profile

The parameters of a Reissner–Nordström spacetime determine two length scales: the Schwarzschild
radius `r_s = 2GM / c²` and the squared charge length scale `r_Q² = GQ² / c⁴`.

-/

/-- The physical parameters of a Reissner–Nordström spacetime: mass `mass`, electric charge
`charge` in Gaussian units, Newton's gravitational constant `G`, and speed of light `c`. The
constants `G` and `c` default to `1`, giving geometric units. -/
structure ReissnerNordstrom where
  /-- The mass of the central body. -/
  mass : ℝ
  /-- The electric charge of the central body in Gaussian units. -/
  charge : ℝ
  /-- Newton's gravitational constant (defaults to `1` for geometric units). -/
  G : GravitationalConstant := 1
  /-- The speed of light (defaults to `1` for geometric units). -/
  c : SpeedOfLight := 1

namespace ReissnerNordstrom

/-- The Schwarzschild radius `2GM / c²` associated with the mass of a Reissner–Nordström
spacetime. -/
noncomputable def schwarzschildRadius (rn : ReissnerNordstrom) : ℝ :=
  2 * (rn.G : ℝ) * rn.mass / (rn.c : ℝ) ^ 2

/-- The squared charge length scale `GQ² / c⁴` associated with the electric charge of a
Reissner–Nordström spacetime in Gaussian units. -/
noncomputable def chargeLengthSq (rn : ReissnerNordstrom) : ℝ :=
  (rn.G : ℝ) * rn.charge ^ 2 / (rn.c : ℝ) ^ 4

/-- The radial metric function of a Reissner–Nordström spacetime as a function of the areal
radius. -/
noncomputable def profile (rn : ReissnerNordstrom) : ℝ → ℝ :=
  fun r => 1 - rn.schwarzschildRadius / r + rn.chargeLengthSq / r ^ 2

private lemma profile_eq_mul_inv (rn : ReissnerNordstrom) :
    rn.profile = fun r : ℝ =>
      1 - rn.schwarzschildRadius * r⁻¹ + rn.chargeLengthSq * (r ^ 2)⁻¹ := by
  funext r
  simp [profile, div_eq_mul_inv]

/-!

## B. Physical properties

The radial metric function reduces to the Schwarzschild profile when the charge vanishes, has
horizons at the roots of the quadratic horizon equation, and approaches unity at spatial infinity.

-/

/-- When the electric charge vanishes, the Reissner–Nordström radial metric function reduces to the
Schwarzschild radial profile. -/
lemma profile_charge_zero (rn : ReissnerNordstrom) (hQ : rn.charge = 0) (r : ℝ) :
    rn.profile r = 1 - rn.schwarzschildRadius / r := by
  simp [profile, chargeLengthSq, hQ]

/-- Away from the origin, the horizons of the Reissner–Nordström metric are the roots of the
quadratic horizon equation. -/
lemma profile_eq_zero_iff (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    rn.profile r = 0 ↔ r ^ 2 - rn.schwarzschildRadius * r + rn.chargeLengthSq = 0 := by
  simp only [profile]
  constructor <;> intro h
  · have hmul := congrArg (· * r ^ 2) h
    simp only [zero_mul] at hmul
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    field_simp [hr, hr2] at hmul
    linarith
  · field_simp [hr]
    linarith

/-- The Reissner–Nordström radial metric function approaches unity at spatial infinity, reflecting
asymptotic flatness. -/
lemma tendsto_profile_atTop (rn : ReissnerNordstrom) :
    Filter.Tendsto rn.profile Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun r : ℝ => rn.schwarzschildRadius / r) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop Filter.tendsto_id rn.schwarzschildRadius
  have h2 : Filter.Tendsto (fun r : ℝ => rn.chargeLengthSq / r ^ 2) Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact Filter.Tendsto.const_div_atTop hp rn.chargeLengthSq
  have h : Filter.Tendsto
      (fun r : ℝ => 1 - rn.schwarzschildRadius / r + rn.chargeLengthSq / r ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
  exact h

/-!

## C. Derivatives of the radial metric function

The profile is a sum of inverse powers of the radius, so its derivatives and their differentiability
away from the origin follow from `r ≠ 0` alone.

-/

lemma hasDerivAt_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt rn.profile
      (rn.schwarzschildRadius / r ^ 2 - 2 * rn.chargeLengthSq / r ^ 3) r := by
  rw [rn.profile_eq_mul_inv]
  have h₁ : HasDerivAt
      (fun s : ℝ => 1 - rn.schwarzschildRadius * s⁻¹)
      (0 - (0 * r⁻¹ + rn.schwarzschildRadius * -(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const (x := r) 1).sub
      ((hasDerivAt_const (x := r) rn.schwarzschildRadius).mul (hasDerivAt_inv hr))
  have h₂ : HasDerivAt
      (fun s : ℝ => rn.chargeLengthSq * (s ^ 2)⁻¹)
      (rn.chargeLengthSq * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (hp.inv (pow_ne_zero 2 hr)).const_mul rn.chargeLengthSq
  have h := h₁.add h₂
  convert h using 1
  field_simp
  ring

/-- The Reissner–Nordström radial metric function is differentiable away from the origin. -/
lemma differentiableAt_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ rn.profile r :=
  (rn.hasDerivAt_profile hr).differentiableAt

/-- The first radial derivative of the Reissner–Nordström metric function away from the origin. -/
lemma deriv_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    deriv rn.profile r = rn.schwarzschildRadius / r ^ 2 - 2 * rn.chargeLengthSq / r ^ 3 :=
  (rn.hasDerivAt_profile hr).deriv

lemma hasDerivAt_deriv_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv rn.profile)
      (-2 * rn.schwarzschildRadius / r ^ 3 + 6 * rn.chargeLengthSq / r ^ 4) r := by
  have heq : deriv rn.profile =ᶠ[nhds r]
      fun s => rn.schwarzschildRadius * (s ^ 2)⁻¹ - 2 * rn.chargeLengthSq * (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    simp only [rn.deriv_profile hs, div_eq_mul_inv]
  have h₂ : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hp.inv (pow_ne_zero 2 hr)
  have h₃ : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-(3 * r ^ 2) / (r ^ 3) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    exact hp.inv (pow_ne_zero 3 hr)
  have h : HasDerivAt
      (fun s : ℝ => rn.schwarzschildRadius * (s ^ 2)⁻¹ - 2 * rn.chargeLengthSq * (s ^ 3)⁻¹)
      (rn.schwarzschildRadius * (-(2 * r) / (r ^ 2) ^ 2) -
        (2 * rn.chargeLengthSq) * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r :=
    (h₂.const_mul rn.schwarzschildRadius).sub (h₃.const_mul (2 * rn.chargeLengthSq))
  have h' : HasDerivAt (deriv rn.profile)
      (rn.schwarzschildRadius * (-(2 * r) / (r ^ 2) ^ 2) -
        (2 * rn.chargeLengthSq) * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r :=
    h.congr_of_eventuallyEq heq
  convert h' using 1
  field_simp
  ring

/-- The first radial derivative of the Reissner–Nordström metric function is differentiable away
from the origin. -/
lemma differentiableAt_deriv_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv rn.profile) r :=
  (rn.hasDerivAt_deriv_profile hr).differentiableAt

/-- The second radial derivative of the Reissner–Nordström metric function away from the origin. -/
lemma deriv_deriv_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv rn.profile) r =
      -2 * rn.schwarzschildRadius / r ^ 3 + 6 * rn.chargeLengthSq / r ^ 4 :=
  (rn.hasDerivAt_deriv_profile hr).deriv

lemma eventually_differentiableAt_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ rn.profile s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact rn.differentiableAt_profile hs

/-- The Reissner–Nordström radial metric function is twice continuously differentiable away from
the origin. -/
lemma contDiffAt_profile (rn : ReissnerNordstrom) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 rn.profile r := by
  rw [rn.profile_eq_mul_inv]
  refine ContDiffAt.add (ContDiffAt.sub contDiffAt_const ?_) ?_
  · exact contDiffAt_const.mul (contDiffAt_id.inv hr)
  · exact contDiffAt_const.mul ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hr))

/-!

## D. Geometric units

Setting Newton's gravitational constant and the speed of light to unity recovers the standard
geometric-units expressions for the profile and its derivatives.

-/

/-- The Reissner–Nordström parameters in geometric units, where Newton's gravitational constant
and the speed of light are set to unity. -/
def geometric (M Q : ℝ) : ReissnerNordstrom where
  mass := M
  charge := Q

@[simp]
lemma schwarzschildRadius_geometric (M Q : ℝ) :
    (geometric M Q).schwarzschildRadius = 2 * M := by
  simp [geometric, schwarzschildRadius]

@[simp]
lemma chargeLengthSq_geometric (M Q : ℝ) :
    (geometric M Q).chargeLengthSq = Q ^ 2 := by
  simp [geometric, chargeLengthSq]

@[simp]
lemma profile_geometric (M Q r : ℝ) :
    (geometric M Q).profile r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by
  simp [profile]

lemma deriv_profile_geometric (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (geometric M Q).profile r = 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 := by
  simpa using (geometric M Q).deriv_profile hr

lemma deriv_deriv_profile_geometric (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (geometric M Q).profile) r = -4 * M / r ^ 3 + 6 * Q ^ 2 / r ^ 4 := by
  rw [deriv_deriv_profile (geometric M Q) hr]
  simp only [schwarzschildRadius_geometric, chargeLengthSq_geometric]
  ring

end ReissnerNordstrom

end Metrics

end GeneralRelativity
