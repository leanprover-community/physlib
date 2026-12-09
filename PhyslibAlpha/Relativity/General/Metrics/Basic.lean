/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The profile of a static diagonal quadric chart

The profile combinations `f'/(2f)` and `f f'/2` that the time-time and radial connection symbols of
every static diagonal quadric chart are built from, with their derivatives.

## i. Overview

Each quadric chart carries a static diagonal line element whose time-time and radial components are
`-f(ξ)` and `f(ξ)⁻¹` for a single profile `f` of that chart's radial coordinate. Whatever the chart,
the connection then carries `Γ^t_{tξ} = f'/(2f)`, `Γ^ξ_{tt} = f f'/2` and `Γ^ξ_{ξξ} = -f'/(2f)`, so
the curvature components that differentiate those symbols need the derivatives of these profile
combinations and nothing else. The symbols `Γ^t_{tξ}` and `Γ^ξ_{ξξ}` share a profile up to sign, so
one lemma covers both, and `Γ^ξ_{tt}` takes the second.

Those derivatives are one-variable statements about `f`, independent of the chart that `f` belongs
to, and they are recorded here once instead of in each chart folder. The chart folders keep what is
genuinely theirs: the two scales, the closed forms of the nine nonvanishing symbols, and the
closed-form table with its case analysis over the index triple.

## ii. Key results

- `GeneralRelativity.Metrics.deriv_derivFn_div_two_mul` : the derivative of `f'/(2f)`, the profile
  of the symbols `Γ^t_{tξ}` and `Γ^ξ_{ξξ}`.
- `GeneralRelativity.Metrics.deriv_metricFn_mul_derivFn_div_two` : the derivative of `f f'/2`, the
  profile of the symbol `Γ^ξ_{tt}`.
- `GeneralRelativity.Metrics.deriv_neg_derivFn_div_two_mul` : the derivative of `-f'/(2f)`, the sign
  twin of the first profile, which the chart branches use for `Γ^ξ_{ξξ}`.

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

end Metrics

end GeneralRelativity
