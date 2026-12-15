/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Scaling limits and integrated errors

Control an approximation under an integral.

## i. Overview

The weight and regulator are fixed. The scaled kernel must admit a common
integrable majorant near the limit. The finite error estimate also applies to
complex oscillatory approximations with no normalized pointwise limit.

## ii. Key results

- `integral` handles powers and logarithms.
- `error` propagates an explicit remainder bound.
- `taylor` gives a finite error from a derivative envelope.

## iii. Table of contents

- A. Regular variation
- B. Integrated truncation error

## iv. References

- Mathlib, `tendsto_integral_filter_of_dominated_convergence`.
-/

open Complex MeasureTheory Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace SoftLimit

/-!
## A. Regular variation
-/

/-- A common integrable bound on the *scaled* kernel for a fixed weight K. -/
structure Dominated (T K : ℝ → ℂ) (f : ℝ → ℝ) (D : ℝ → ℝ) : Prop where
  integrable : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    IntegrableOn (fun x => K x * T (r*x)) (Ioi 0)
  bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume.restrict (Ioi 0),
    ‖K x * T (r*x) / (f r : ℂ)‖ ≤ D x
  majorant : IntegrableOn D (Ioi 0)

/-- Pull a real scaling law, including a slowly varying factor, through a weighted integral. -/
lemma integral {T K : ℝ → ℂ} {C : ℂ} {D L : ℝ → ℝ} {α : ℝ}
    (hT : Tendsto (fun z => T z / (↑(z ^ α * L z) : ℂ)) (𝓝[>] 0) (𝓝 C))
    (hL : ∀ x : ℝ, 0 < x → Tendsto (fun r => L (r*x) / L r) (𝓝[>] 0) (𝓝 1))
    (hne : ∀ᶠ z in 𝓝[>] (0 : ℝ), L z ≠ 0)
    (hd : Dominated T K (fun r => r ^ α * L r) D) :

    Tendsto (fun r => ∫ x in Ioi 0, K x * T (r*x) / (↑(r ^ α * L r) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, K x * C * ↑(x ^ α))) := by
  let F := fun r x => K x * T (r*x) / (↑(r ^ α * L r) : ℂ)
  have lim : Tendsto (fun r => ∫ x in Ioi 0, F r x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi 0, K x * C * ↑(x ^ α))) := by
    refine tendsto_integral_filter_of_dominated_convergence D ?_ hd.bound hd.majorant ?_
    · filter_upwards [hd.integrable] with r hr
      exact (Integrable.div_const hr _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' := mem_Ioi.mp hx
    have hmul : Tendsto (fun r => r*x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).mul_const x
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hr hx'
    have hs := (continuous_ofReal.tendsto 1).comp (hL x hx')
    have hh := (((hT.comp hmul).const_mul (K x)).mul_const
      (↑(x ^ α) : ℂ)).mul hs
    rw [ofReal_one, mul_one] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin, hmul.eventually hne, hne] with r hr hm hn
    have hr' := mem_Ioi.mp hr
    simp only [F, Function.comp_apply, Real.mul_rpow hr'.le hx'.le, ofReal_mul, ofReal_div]
    have hxne := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx' α).ne'
    have hmne := ofReal_ne_zero.mpr hm
    field_simp
  exact lim

/-!
## B. Integrated truncation error
-/

/-- Integrate a pointwise estimate for an approximation A. The remainder bound
may depend on the integration variable, and only A and D need integrability proofs. -/
lemma error {X : Type*} [MeasurableSpace X] {μ : Measure X} {F A : X → ℂ}
    {ε : ℝ} {D : X → ℝ} (hA : Integrable A μ) (hD : Integrable D μ)
    (hF : AEStronglyMeasurable F μ) (h : ∀ᵐ x ∂μ, ‖F x - A x‖ ≤ ε * D x) :
    Integrable F μ ∧ ‖(∫ x, F x ∂μ) - ∫ x, A x ∂μ‖ ≤ ε * ∫ x, D x ∂μ := by
  have hr : Integrable (fun x => F x - A x) μ :=
    (hD.const_mul ε).mono' (hF.sub hA.aestronglyMeasurable) h
  have hi : Integrable F μ := by
    change Integrable (F - A) μ at hr
    simpa using hr.add hA
  refine ⟨hi, ?_⟩
  rw [← integral_sub hi hA, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hD.const_mul ε) h

/-- Uniform Taylor truncation inside an integral, for a nonnegative expansion
parameter. The bound on the next derivative may vary over the integration
domain. Only the Taylor polynomial at the evaluation point needs an independent
integrability proof. The factorial is the one in Mathlib's norm estimate. -/
lemma taylor {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ → ℂ}
    {D : X → ℝ} {r R : ℝ} {n : ℕ} (hr : r ∈ Icc 0 R)
    (hf : ∀ᵐ x ∂μ, ContDiffOn ℝ (n + 1) (F x) (Icc 0 R))
    (hb : ∀ᵐ x ∂μ, ∀ y ∈ Icc 0 R,
      ‖iteratedDerivWithin (n + 1) (F x) (Icc 0 R) y‖ ≤ D x)
    (hD : Integrable D μ) (hm : AEStronglyMeasurable (fun x => F x r) μ)
    (hp : Integrable (fun x => taylorWithinEval (F x) n (Icc 0 R) 0 r) μ) :
    Integrable (fun x => F x r) μ ∧
    ‖(∫ x, F x r ∂μ) - ∫ x, taylorWithinEval (F x) n (Icc 0 R) 0 r ∂μ‖ ≤
      r^(n+1) / n.factorial * ∫ x, D x ∂μ := by
  apply error hp hD hm
  filter_upwards [hf, hb] with x hx hdx
  apply (taylor_mean_remainder_bound hx hr hdx).trans_eq
  rw [sub_zero]
  ring

end SoftLimit
