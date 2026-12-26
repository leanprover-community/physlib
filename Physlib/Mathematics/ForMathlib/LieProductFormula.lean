/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Andrea Palessandro, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
/-!
# The Lie product formula

The exponential of a sum as a limit of products of exponentials.

## i. Overview

When two matrices `X` and `Y` do not commute, `exp (X + Y)` cannot in general be split into
`exp X * exp Y`. The Lie product formula gets around this by splitting the exponential over `n`
small steps. Each step introduces an error of order `1 / n ^ 2`, so the total error is of order
`1 / n` and vanishes as `n` becomes large. Since only the first-order behaviour of each step
matters, the same argument applies to any curve through the identity, and in any real Banach
algebra.

## ii. Key results

- `NormedSpace.tendsto_pow_of_hasDerivAt` : the limit of powers along a curve through the identity.
- `NormedSpace.tendsto_exp_mul_exp_pow` : the Lie product formula.

## iii. Table of contents

- A. Powers along a curve through the identity
- B. The Lie product formula

## iv. References

* B. C. Hall, An Elementary Introduction to Groups and Representations, Theorem 3.9 (the Lie
  product formula for matrices), p. 34 (https://arxiv.org/pdf/math-ph/0005032#page=40).
  [ref: hall2000elementary]

-/

public section

open Filter Topology

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-!

## A. Powers along a curve through the identity

Consider a curve which passes through the identity with derivative `X`. To first order, a step of
size `t / n` along the curve is the exponential of `(t / n) • X`, so the product of `n` such steps
tends to the exponential of `t • X`.

-/

/-- Powers along a curve passing through the identity with derivative `X` tend to `exp (t • X)`. -/
lemma tendsto_pow_of_hasDerivAt {γ : ℝ → 𝔸} {X : 𝔸} (h1 : γ 0 = 1) (hγ : HasDerivAt γ X 0)
    (t : ℝ) : Tendsto (fun n : ℕ => γ ((n : ℝ)⁻¹ * t) ^ n) atTop (𝓝 (exp (t • X))) := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ _
  have he : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp _ _
  have h0 : L 1 = 0 := by
    rw [← exp_zero (𝔸 := 𝔸)]
    exact he.localInverse_apply_image
  have hL : HasFDerivAt L (1 : 𝔸 →L[ℝ] 𝔸) (γ (0 * t)) := by
    rw [zero_mul, h1, ← exp_zero (𝔸 := 𝔸)]
    exact he.to_localInverse.hasFDerivAt
  have hg : HasDerivAt γ X (0 * t) := by rwa [zero_mul]
  have hd : HasDerivAt (fun s : ℝ => L (γ (s * t))) (t • X) 0 := by
    simpa only [Function.comp_def, one_apply_eq_self] using
      hL.comp_hasDerivAt 0 (hg.scomp (0 : ℝ) (hasDerivAt_mul_const t))
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => n • L (γ ((n : ℝ)⁻¹ * t))) atTop (𝓝 (t • X)) := by
    refine (hd.tendsto_slope_zero_right.comp hinv).congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_mul, h1, h0, sub_zero, inv_inv,
      Nat.cast_smul_eq_nsmul]
  have hc : Tendsto (fun n : ℕ => γ ((n : ℝ)⁻¹ * t)) atTop (𝓝 (exp 0)) := by
    rw [exp_zero, ← h1]
    exact hγ.continuousAt.tendsto.comp (by simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const t)
  refine ((exp_continuous.tendsto _).comp hlim).congr' ?_
  filter_upwards [hc.eventually he.eventually_right_inverse] with n hn
  exact (exp_nsmul n _).trans (congrArg (· ^ n) hn)

/-!

## B. The Lie product formula

We apply this to the curve `exp (s • X) * exp (s • Y)`. Its derivative at the identity is `X + Y`,
since the order of the factors does not matter to first order.

-/

/-- The derivative at `0` of `t ↦ exp (t • x) * exp (t • y)` is `x + y`. -/
lemma _root_.hasDerivAt_exp_smul_mul_exp_smul_zero {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸]
    [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (x y : 𝔸) :
    HasDerivAt (fun t : 𝕂 ↦ exp (t • x) * exp (t • y)) (x + y) 0 := by
  simpa using (hasDerivAt_exp_smul_const x (0 : 𝕂)).fun_mul (hasDerivAt_exp_smul_const y (0 : 𝕂))

/-- The Lie product formula for the exponential of a sum in a real Banach algebra. -/
lemma tendsto_exp_mul_exp_pow (X Y : 𝔸) :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • X) * exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (exp (X + Y))) := by
  simpa using tendsto_pow_of_hasDerivAt (by simp) (hasDerivAt_exp_smul_mul_exp_smul_zero X Y) 1

end NormedSpace
