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
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import Physlib.Relativity.SpeedOfLight

/-!

# The Reissner–Nordström radial profile

The charged profile `f(r) = 1 - 2GM/(c²r) + GQ²/(c⁴r²)` and its derivatives.

## i. Overview

Every static chart of the Reissner–Nordström family carries the same radial metric function, the
profile `f(r) = 1 - 2GM/(c²r) + GQ²/(c⁴r²)`, where `G` is Newton's gravitational constant, `c`
is the speed of light, `M` is the mass, and `Q` is the electric charge in Gaussian units. The
charts differ in their spatial scales, not in the profile. The derivative `f'`, the second
derivative `f''`, and their differentiability away from `r = 0` are stated once here and reused by
each chart's family file. The arguments `G` and `c` default to `1`, which gives geometric units.

The profile is a sum of inverse powers of the radius, so every derivative fact follows from
`r ≠ 0` alone. The horizons, the roots of `r² - 2(GM/c²)r + GQ²/c⁴ = 0`, are excluded automatically
by the chart condition `f(r) ≠ 0`.

## ii. Key results

- `Metrics.reissnerNordstromProfile` : the profile `f(r) = 1 - 2GM/(c²r) + GQ²/(c⁴r²)`.
- `Metrics.reissnerNordstromProfile_deriv` : `f' = 2GM/(c²r²) - 2GQ²/(c⁴r³)` away from `r = 0`.
- `Metrics.reissnerNordstromProfile_deriv_deriv` : `f'' = -4GM/(c²r³) + 6GQ²/(c⁴r⁴)` away from
  `r = 0`.
- `Metrics.reissnerNordstromProfile_deriv_differentiableAt` : `f'` is differentiable away from
  `r = 0`.
- `Metrics.reissnerNordstromProfile_contDiffAt` : `f` is `C²` away from `r = 0`.

## iii. Table of contents

- A. The profile
- B. Derivatives of the radial metric function

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 31 (Sec. 31.2).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

/-!

## A. The profile

The charge enters through `GQ²/(c⁴r²)`, so the profile agrees with Schwarzschild exactly when
`Q = 0`.

-/

/-- The Reissner–Nordström radial metric function for mass `M`, electric charge `Q` in Gaussian
units, Newton's gravitational constant `G`, and speed of light `c`. The parameters `G` and `c`
default to `1`, giving geometric units. -/
noncomputable def reissnerNordstromProfile (M Q : ℝ)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) : ℝ → ℝ :=
  fun r => 1 - ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) / r +
    (((G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) / r ^ 2

/-- The Reissner–Nordström profile written with inverse powers of the radius. -/
lemma reissnerNordstromProfile_inv (M Q : ℝ) (G : GravitationalConstant := 1)
    (c : SpeedOfLight := 1) :
    reissnerNordstromProfile M Q G c = fun r : ℝ =>
      1 - ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * r⁻¹ +
        (((G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (r ^ 2)⁻¹ := by
  funext r
  simp [reissnerNordstromProfile, div_eq_mul_inv]

/-!

## B. Derivatives of the radial metric function

The profile is a sum of inverse powers of the radius, so its derivatives and their differentiability
away from `r = 0` follow from `r ≠ 0` alone.

-/

/-- The Reissner–Nordström profile has derivative `2GM/(c²r²) - 2GQ²/(c⁴r³)` away from the
origin. -/
lemma reissnerNordstromProfile_hasDerivAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    HasDerivAt (reissnerNordstromProfile M Q G c)
      (((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) / r ^ 2 -
        ((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) / r ^ 3) r := by
  rw [reissnerNordstromProfile_inv M Q G c]
  have h₁ : HasDerivAt
      (fun s : ℝ => 1 - ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * s⁻¹)
      (0 - (0 * r⁻¹ + ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * -(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const (x := r) 1).sub
      ((hasDerivAt_const (x := r) ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2)).mul
        (hasDerivAt_inv hr))
  have h₂ : HasDerivAt
      (fun s : ℝ => (((G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (s ^ 2)⁻¹)
      ((((G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (hp.inv (pow_ne_zero 2 hr)).const_mul (((G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4)
  have h := h₁.add h₂
  convert h using 1
  field_simp
  ring

/-- The Reissner–Nordström profile is differentiable away from the origin. -/
lemma reissnerNordstromProfile_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    DifferentiableAt ℝ (reissnerNordstromProfile M Q G c) r :=
  (reissnerNordstromProfile_hasDerivAt M Q hr G c).differentiableAt

/-- The derivative of the Reissner–Nordström profile is `2GM/(c²r²) - 2GQ²/(c⁴r³)` away from
the origin. -/
lemma reissnerNordstromProfile_deriv (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    deriv (reissnerNordstromProfile M Q G c) r =
      ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) / r ^ 2 -
        ((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) / r ^ 3 :=
  (reissnerNordstromProfile_hasDerivAt M Q hr G c).deriv

/-- The derivative of the Reissner–Nordström profile is differentiable away from the origin. -/
lemma reissnerNordstromProfile_deriv_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    DifferentiableAt ℝ (deriv (reissnerNordstromProfile M Q G c)) r := by
  have heq : deriv (reissnerNordstromProfile M Q G c) =ᶠ[nhds r]
      fun s => ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * (s ^ 2)⁻¹ -
        ((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    simp only [reissnerNordstromProfile_deriv M Q hs G c, div_eq_mul_inv]
  have h₂ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 2)⁻¹) r :=
    (differentiableAt_pow 2).inv (pow_ne_zero 2 hr)
  have h₃ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 3)⁻¹) r :=
    (differentiableAt_pow 3).inv (pow_ne_zero 3 hr)
  exact (((differentiableAt_const ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2)).mul h₂).sub
    ((differentiableAt_const (((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4))).mul h₃)).congr_of_eventuallyEq
      heq

/-- The second derivative of the Reissner–Nordström profile is
`-4GM/(c²r³) + 6GQ²/(c⁴r⁴)` away from the origin. -/
lemma reissnerNordstromProfile_deriv_deriv (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    deriv (deriv (reissnerNordstromProfile M Q G c)) r =
      -((4 * (G : ℝ) * M) / (c : ℝ) ^ 2) / r ^ 3 +
        ((6 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) / r ^ 4 := by
  have heq : deriv (reissnerNordstromProfile M Q G c) =ᶠ[nhds r]
      fun s => ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * (s ^ 2)⁻¹ -
        ((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    simp only [reissnerNordstromProfile_deriv M Q hs G c, div_eq_mul_inv]
  rw [Filter.EventuallyEq.deriv_eq heq]
  have h₂ : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hp.inv (pow_ne_zero 2 hr)
  have h₃ : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-(3 * r ^ 2) / (r ^ 3) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    exact hp.inv (pow_ne_zero 3 hr)
  have h : HasDerivAt
      (fun s : ℝ => ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * (s ^ 2)⁻¹ -
        ((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (s ^ 3)⁻¹)
      (((2 * (G : ℝ) * M) / (c : ℝ) ^ 2) * (-(2 * r) / (r ^ 2) ^ 2) -
        ((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4) * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r :=
    (h₂.const_mul ((2 * (G : ℝ) * M) / (c : ℝ) ^ 2)).sub
      (h₃.const_mul (((2 * (G : ℝ) * Q ^ 2) / (c : ℝ) ^ 4)))
  rw [h.deriv]
  field_simp
  ring

/-- The Reissner–Nordström profile is differentiable near every point away from the origin. -/
lemma reissnerNordstromProfile_eventually_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (reissnerNordstromProfile M Q G c) s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact reissnerNordstromProfile_differentiableAt M Q hs G c

/-- The Reissner–Nordström profile is twice continuously differentiable away from the origin. -/
lemma reissnerNordstromProfile_contDiffAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (G : GravitationalConstant := 1) (c : SpeedOfLight := 1) :
    ContDiffAt ℝ 2 (reissnerNordstromProfile M Q G c) r := by
  rw [reissnerNordstromProfile_inv M Q G c]
  refine ContDiffAt.add (ContDiffAt.sub contDiffAt_const ?_) ?_
  · exact contDiffAt_const.mul (contDiffAt_id.inv hr)
  · exact contDiffAt_const.mul ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hr))

end Metrics

end GeneralRelativity
