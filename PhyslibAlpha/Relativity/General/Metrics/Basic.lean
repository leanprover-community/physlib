/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The common layer of the metric charts

The lemmas that two or more metric charts share, so that no chart folder repeats them.

## i. Overview

The charts of `Metrics/` are static diagonal line elements, so several of them share the same
one-variable computations even when their coordinate scales differ. This module collects those
computations once, for every chart that needs them: a lemma belongs here as soon as a second chart
shares it, and a chart folder keeps only what is genuinely its own, such as the scales of its
coordinates, the closed forms of its nonvanishing symbols, and the closed-form table with its case
analysis over the index triple.

Two families live here. The first are the profile combinations of the time-time and radial
components `-f(ξ)` and `f(ξ)⁻¹`, namely `f'/(2f)`, `-f'/(2f)` and `f f'/2`, with their derivatives:
whatever the chart, the connection carries `Γ^t_{tξ} = f'/(2f)`, `Γ^ξ_{tt} = f f'/2` and
`Γ^ξ_{ξξ} = -f'/(2f)`, and the symbols `Γ^t_{tξ}` and `Γ^ξ_{ξξ}` share a profile up to sign, so one
lemma covers both.

The second are the profiles of the angular scales. `-r f(r)` is the `Γ^r_{θθ}` of any chart whose
polar scale is `r²`, and `-sin θ cos θ` and `cos θ / sin θ` are the `Γ^φ_{φθ}` of any chart whose
azimuthal scale is `r² sin²θ`.

## ii. Key results

- `GeneralRelativity.Metrics.deriv_derivFn_div_two_mul` : the derivative of `f'/(2f)`, the profile
  of the symbols `Γ^t_{tξ}` and `Γ^ξ_{ξξ}`.
- `GeneralRelativity.Metrics.deriv_metricFn_mul_derivFn_div_two` : the derivative of `f f'/2`, the
  profile of the symbol `Γ^ξ_{tt}`.
- `GeneralRelativity.Metrics.deriv_neg_derivFn_div_two_mul` : the derivative of `-f'/(2f)`, the sign
  twin of the first profile, which the chart branches use for `Γ^ξ_{ξξ}`.
- `GeneralRelativity.Metrics.deriv_neg_mul` : the derivative of `-r f(r)`, the polar profile of a
  chart whose angular scale is `r²`.
- `GeneralRelativity.Metrics.deriv_neg_sin_mul_cos`, `deriv_cos_div_sin` : the derivatives of the
  polar profiles `-sin θ cos θ` and `cot θ` of a chart whose angular scale is `r² sin²θ`.

## iii. Table of contents

- A. Derivatives of the profile combinations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

/-!

## A. Derivatives of the profile combinations

Each combination is differentiated with the quotient or product rule of one-variable calculus, which
is why the results can be stated without reference to a chart.

-/

/-- The derivative of the profile combination `f'/(2f)` carried by the symbols `Γ^t_{tξ}` and
`Γ^ξ_{ξξ}` of a static diagonal chart, as a one-variable `HasDerivAt`, which is the form
`SpaceTime.deriv_comp_coord` consumes. -/
lemma hasDerivAt_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    HasDerivAt (fun u : ℝ => deriv f u / (2 * f u))
      ((deriv (deriv f) s * (2 * f s) - deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2) s :=
  hf'.hasDerivAt.div (hf.hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hf0)

/-- The `deriv` form of `hasDerivAt_derivFn_div_two_mul`. -/
lemma deriv_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    deriv (fun u : ℝ => deriv f u / (2 * f u)) s =
      (deriv (deriv f) s * (2 * f s) - deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2 :=
  (hasDerivAt_derivFn_div_two_mul f s hf hf' hf0).deriv

/-- The derivative of the profile combination `-f'/(2f)` carried by the symbol `Γ^ξ_{ξξ}` of a
static diagonal chart, as a one-variable `HasDerivAt`, the sign twin of
`hasDerivAt_derivFn_div_two_mul`. -/
lemma hasDerivAt_neg_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    HasDerivAt (fun u : ℝ => -(deriv f u) / (2 * f u))
      ((-(deriv (deriv f) s) * (2 * f s) + deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2) s := by
  have hfun : (fun u : ℝ => -(deriv f u) / (2 * f u)) =
      fun u : ℝ => -1 * (deriv f u / (2 * f u)) := by
    funext u
    ring
  rw [hfun]
  have hval : -1 * ((deriv (deriv f) s * (2 * f s) - deriv f s * (2 * deriv f s)) /
      (2 * f s) ^ 2) =
      (-(deriv (deriv f) s) * (2 * f s) + deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2 := by
    ring
  simpa [hval] using (hasDerivAt_derivFn_div_two_mul f s hf hf' hf0).const_mul (-1)

/-- The `deriv` form of `hasDerivAt_neg_derivFn_div_two_mul`. -/
lemma deriv_neg_derivFn_div_two_mul (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) (hf0 : f s ≠ 0) :
    deriv (fun u : ℝ => -(deriv f u) / (2 * f u)) s =
      (-(deriv (deriv f) s) * (2 * f s) + deriv f s * (2 * deriv f s)) / (2 * f s) ^ 2 :=
  (hasDerivAt_neg_derivFn_div_two_mul f s hf hf' hf0).deriv

/-- The derivative of the profile combination `f f'/2` carried by the symbol `Γ^ξ_{tt}` of a static
diagonal chart, as a one-variable `HasDerivAt`. -/
lemma hasDerivAt_metricFn_mul_derivFn_div_two (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) :
    HasDerivAt (fun u : ℝ => f u * deriv f u / 2)
      ((deriv f s * deriv f s + f s * deriv (deriv f) s) / 2) s :=
  (hf.hasDerivAt.mul hf'.hasDerivAt).div_const 2

/-- The `deriv` form of `hasDerivAt_metricFn_mul_derivFn_div_two`. -/
lemma deriv_metricFn_mul_derivFn_div_two (f : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) s) :
    deriv (fun u : ℝ => f u * deriv f u / 2) s =
      (deriv f s * deriv f s + f s * deriv (deriv f) s) / 2 :=
  (hasDerivAt_metricFn_mul_derivFn_div_two f s hf hf').deriv

/-- The derivative of the profile combination `-r f(r)`, carried by the symbol `Γ^r_{θθ}` of a
static diagonal chart whose polar scale is `r²`. -/
lemma deriv_neg_mul (f : ℝ → ℝ) (r : ℝ) (hf : DifferentiableAt ℝ f r) :
    deriv (fun s : ℝ => -(s * f s)) r = -(f r + r * deriv f r) := by
  simp only [deriv.fun_neg', differentiableAt_fun_id, hf, deriv_fun_mul, deriv_id'', one_mul,
    neg_add_rev]

/-- The derivative of the polar profile combination `-sin θ cos θ`, carried by the symbol
`Γ^φ_{θφ}` of a static diagonal chart whose azimuthal scale is `r² sin²θ`. -/
lemma deriv_neg_sin_mul_cos (θ : ℝ) :
    deriv (fun s : ℝ => -(Real.sin s * Real.cos s)) θ = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
  simp only [deriv.fun_neg', Real.differentiableAt_sin, Real.differentiableAt_cos,
    deriv_fun_mul, Real.deriv_sin, Real.deriv_cos', mul_neg, neg_add_rev, neg_neg]
  ring

/-- The derivative of `cot θ`, carried by the symbols `Γ^φ_{φθ}` and `Γ^φ_{θφ}` of a static diagonal
chart whose azimuthal scale is `r² sin²θ`. -/
lemma deriv_cos_div_sin (θ : ℝ) (h : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => Real.cos s / Real.sin s) θ = -((Real.sin θ ^ 2)⁻¹) := by
  simp only [Real.differentiableAt_cos, Real.differentiableAt_sin, ne_eq, h, not_false_eq_true,
    deriv_fun_div, Real.deriv_cos', neg_mul, Real.deriv_sin]
  field_simp [h]
  nlinarith [Real.sin_sq_add_cos_sq θ]

end Metrics

end GeneralRelativity
