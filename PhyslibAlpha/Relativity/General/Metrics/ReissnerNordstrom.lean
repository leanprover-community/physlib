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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The Reissner–Nordström radial profile

The charged profile `f(r) = 1 - 2M/r + Q²/r²` and its derivatives.

## i. Overview

Every static chart of the Reissner–Nordström family carries the same radial metric function: the
profile `f(r) = 1 - 2M/r + Q²/r²`, where `M` is the mass and `Q` the electric charge in geometric
units. The charts differ in their spatial scales, not in the profile, so `f'`, `f''` and the
differentiability of both away from `r = 0` are stated once here and reused by each chart's family
file.

The profile is a sum of inverse powers of the radius, so every derivative fact follows from `r ≠ 0`
alone; the horizons, the roots of `r² - 2Mr + Q² = 0`, are excluded automatically by the chart
condition `f(r) ≠ 0`.

## ii. Key results

- `Metrics.reissnerNordstromFn` : the profile `f(r) = 1 - 2M/r + Q²/r²`.
- `Metrics.reissnerNordstromFn_deriv` : `f' = 2M/r² - 2Q²/r³` away from `r = 0`.
- `Metrics.reissnerNordstromFn_deriv_deriv` : `f'' = -4M/r³ + 6Q²/r⁴` away from `r = 0`.
- `Metrics.reissnerNordstromFn_deriv_differentiableAt` : `f'` is differentiable away from `r = 0`.
- `Metrics.reissnerNordstromFn_contDiffAt` : `f` is `C²` away from `r = 0`.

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

The charge enters through `Q²/r²`, so the profile agrees with Schwarzschild exactly when `Q = 0`.

-/

/-- The Reissner–Nordström radial profile `f(r) = 1 - 2M/r + Q²/r²`: the metric function shared by
every static chart of the family, with mass `M` and charge `Q` in geometric units. -/
noncomputable def reissnerNordstromFn (M Q : ℝ) : ℝ → ℝ :=
  fun r => 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- The radial metric function of the Reissner–Nordström metric, written with inverse powers. -/
lemma reissnerNordstromFn_inv (M Q : ℝ) :
    reissnerNordstromFn M Q = fun r : ℝ => 1 - 2 * M * r⁻¹ + Q ^ 2 * (r ^ 2)⁻¹ := by
  funext r
  simp [reissnerNordstromFn, div_eq_mul_inv]

/-!

## B. Derivatives of the radial metric function

The profile is a sum of inverse powers of the radius, so `f`, `f'` and the differentiability of both
follow from `r ≠ 0` alone.

-/

/-- The Reissner–Nordström profile has derivative `f' = 2M/r² - 2Q²/r³` away from `r = 0`. -/
lemma reissnerNordstromFn_hasDerivAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (reissnerNordstromFn M Q) (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3) r := by
  rw [reissnerNordstromFn_inv]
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
lemma reissnerNordstromFn_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (reissnerNordstromFn M Q) r :=
  (reissnerNordstromFn_hasDerivAt M Q hr).differentiableAt

/-- The derivative of the Reissner–Nordström profile is `f' = 2M/r² - 2Q²/r³` away from `r = 0`,
so callers of the curvature lemmas need not identify `deriv` themselves. -/
lemma reissnerNordstromFn_deriv (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (reissnerNordstromFn M Q) r = 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 :=
  (reissnerNordstromFn_hasDerivAt M Q hr).deriv

/-- The derivative of the Reissner–Nordström profile is differentiable away from `r = 0`: this is
the `hf'` hypothesis of the curvature lemmas, discharged for the profile. -/
lemma reissnerNordstromFn_deriv_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (reissnerNordstromFn M Q)) r := by
  have heq : deriv (reissnerNordstromFn M Q) =ᶠ[nhds r]
      fun s => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [reissnerNordstromFn_deriv M Q hs, div_eq_mul_inv, div_eq_mul_inv]
  have h₂ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 2)⁻¹) r :=
    (differentiableAt_pow 2).inv (pow_ne_zero 2 hr)
  have h₃ : DifferentiableAt ℝ (fun s : ℝ => (s ^ 3)⁻¹) r :=
    (differentiableAt_pow 3).inv (pow_ne_zero 3 hr)
  exact (((differentiableAt_const (2 * M)).mul h₂).sub
    ((differentiableAt_const (2 * Q ^ 2)).mul h₃)).congr_of_eventuallyEq heq

/-- The derivative of the derivative of the Reissner–Nordström profile is `f'' = -4M/r³ + 6Q²/r⁴`
away from `r = 0`, so the curvature values can be written without any `deriv`. -/
lemma reissnerNordstromFn_deriv_deriv (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (reissnerNordstromFn M Q)) r = -4 * M / r ^ 3 + 6 * Q ^ 2 / r ^ 4 := by
  have heq : deriv (reissnerNordstromFn M Q) =ᶠ[nhds r]
      fun s => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [reissnerNordstromFn_deriv M Q hs, div_eq_mul_inv, div_eq_mul_inv]
  rw [Filter.EventuallyEq.deriv_eq heq]
  have h₂ : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hp.inv (pow_ne_zero 2 hr)
  have h₃ : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-(3 * r ^ 2) / (r ^ 3) ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    exact hp.inv (pow_ne_zero 3 hr)
  have h : HasDerivAt (fun s : ℝ => 2 * M * (s ^ 2)⁻¹ - 2 * Q ^ 2 * (s ^ 3)⁻¹)
      (2 * M * (-(2 * r) / (r ^ 2) ^ 2) - 2 * Q ^ 2 * (-(3 * r ^ 2) / (r ^ 3) ^ 2)) r :=
    (h₂.const_mul (2 * M)).sub (h₃.const_mul (2 * Q ^ 2))
  rw [h.deriv]
  field_simp
  ring

/-- The Reissner–Nordström profile is differentiable on a neighbourhood of every point away from
`r = 0`. -/
lemma reissnerNordstromFn_eventually_differentiableAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (reissnerNordstromFn M Q) s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact reissnerNordstromFn_differentiableAt M Q hs

/-- The Reissner–Nordström profile is `C²` away from `r = 0`: this is the `hc2` hypothesis of the
chart's Kretschmann value, discharged for the profile. -/
lemma reissnerNordstromFn_contDiffAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (reissnerNordstromFn M Q) r := by
  rw [reissnerNordstromFn_inv]
  refine ContDiffAt.add (ContDiffAt.sub contDiffAt_const ?_) ?_
  · exact contDiffAt_const.mul (contDiffAt_id.inv hr)
  · exact contDiffAt_const.mul ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hr))

end Metrics

end GeneralRelativity
