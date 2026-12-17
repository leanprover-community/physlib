/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import Physlib.SpaceAndTime.Space.Integrals.IntegrationByParts
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
/-!

# The integral of the Laplacian against a function on `Space d`

## i. Overview

Integration by parts gives Green's first identity on `Space d`: for a twice differentiable
function `f`, the integral of `f̄ Δf` equals minus the integral of `‖∇f‖²`, provided the
integrands are integrable, so that there are no boundary terms.

For a Schwartz map `ψ` all integrability hypotheses hold. The identity then bounds the integral
`∑ᵢ ∫ ‖∂ᵢψ‖²` by `‖Δψ‖` and `‖ψ‖`, with an arbitrary weight `s` on one of the two norms. In
quantum mechanics of a particle on `Space d`, this integral is the quadratic form of the kinetic
energy up to the factor `ħ² / 2m`.

## ii. Key results

- `Space.integral_conj_mul_deriv_deriv` : `∫ f̄ ∂ᵢ∂ᵢf = -∫ ‖∂ᵢf‖²` for integrable `f`.
- `Space.sum_integral_norm_deriv_sq_eq` : `∑ᵢ ∫ ‖∂ᵢf‖² = -Re ∫ f̄ ∑ᵢ ∂ᵢ∂ᵢf`.
- `Space.sum_integral_norm_deriv_sq_eq_schwartzMap` : the same for a Schwartz map with its
  Laplacian `Δψ`.
- `Space.sum_integral_norm_deriv_sq_le` : `∑ᵢ ∫ ‖∂ᵢψ‖² ≤ s/2 ∫ ‖Δψ‖² + 1/(2s) ∫ ‖ψ‖²`.

## iii. Table of contents

- A. Green's first identity
- B. Schwartz maps

## iv. References

* None.

-/

@[expose] public section

namespace Space

open SchwartzMap Complex MeasureTheory
open scoped Laplacian LineDeriv

variable {d : ℕ}

/-!

## A. Green's first identity

-/

lemma integral_conj_mul_deriv_deriv (i : Fin d) {f : Space d → ℂ} (hf : ContDiff ℝ 2 f)
    (h₁ : Integrable fun x => ‖∂[i] f x‖ ^ 2)
    (h₂ : Integrable fun x => (starRingEnd ℂ) (f x) * ∂[i] (∂[i] f) x)
    (h₃ : Integrable fun x => (starRingEnd ℂ) (f x) * ∂[i] f x) :
    ∫ x, (starRingEnd ℂ) (f x) * ∂[i] (∂[i] f) x = -∫ x, ((‖∂[i] f x‖ ^ 2 : ℝ) : ℂ) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hd : Differentiable ℝ (∂[i] f) := by
    rw [deriv_eq_fderiv_fun]
    exact ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable (by simp)
  have e : ∀ x, ∂[i] (fun x => (starRingEnd ℂ) (f x)) x * ∂[i] f x = ((‖∂[i] f x‖ ^ 2 : ℝ) : ℂ) :=
    fun x => by simp [deriv_conj (hf.differentiable (by simp) x), conj_mul']
  rw [integral_mul_deriv_of_integrable i (by fun_prop) hd (by simp_rw [e]; exact h₁.ofReal) h₂ h₃]
  simp_rw [e]

lemma sum_integral_norm_deriv_sq_eq {f : Space d → ℂ} (hf : ContDiff ℝ 2 f)
    (h₁ : ∀ i, Integrable fun x => ‖∂[i] f x‖ ^ 2)
    (h₂ : ∀ i, Integrable fun x => (starRingEnd ℂ) (f x) * ∂[i] (∂[i] f) x)
    (h₃ : ∀ i, Integrable fun x => (starRingEnd ℂ) (f x) * ∂[i] f x) :
    ∑ i, ∫ x, ‖∂[i] f x‖ ^ 2 = -(∫ x, (starRingEnd ℂ) (f x) * ∑ i, ∂[i] (∂[i] f) x).re := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h₂ i)]
  simp_rw [integral_conj_mul_deriv_deriv _ hf (h₁ _) (h₂ _) (h₃ _), integral_complex_ofReal]
  simp

/-!

## B. Schwartz maps

-/

lemma sum_integral_norm_deriv_sq_eq_schwartzMap (ψ : 𝓢(Space d, ℂ)) :
    ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 = -(∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x).re := by
  have hΔ (x : Space d) : Δ ψ x = ∑ i, ∂[i] (∂[i] ψ) x := by
    rw [SchwartzMap.laplacian_apply]
    exact laplacian_eq_sum_deriv_deriv _ x
      (((ψ.smooth 2).fderiv_right (m := 1) le_rfl).differentiable (by simp) x)
  simp_rw [hΔ]
  exact sum_integral_norm_deriv_sq_eq (ψ.smooth 2)
    (integrable_norm_sq_deriv_schwartzMap · ψ)
    (fun i => Function.HasTemperateGrowth.integrable_mul_schwartzMap (by fun_prop)
      (∂_{basis i} (∂_{basis i} ψ)))
    (fun i => Function.HasTemperateGrowth.integrable_mul_schwartzMap (by fun_prop)
      (∂_{basis i} ψ))

/-- The integral `∑ᵢ ∫ ‖∂ᵢψ‖²` is bounded by `‖Δψ‖` and `‖ψ‖` with an arbitrary weight `s`. -/
lemma sum_integral_norm_deriv_sq_le (ψ : 𝓢(Space d, ℂ)) {s : ℝ} (hs : 0 < s) :
    ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 ≤
      s / 2 * (∫ x, ‖Δ ψ x‖ ^ 2) + (2 * s)⁻¹ * ∫ x, ‖ψ x‖ ^ 2 := by
  have hiA : Integrable (fun x => ‖Δ ψ x‖ ^ 2) volume :=
    ((Δ ψ).memLp ((2 : ℕ) : ENNReal) volume).integrable_norm_pow two_ne_zero
  have hiB : Integrable (fun x => ‖ψ x‖ ^ 2) volume :=
    (ψ.memLp ((2 : ℕ) : ENNReal) volume).integrable_norm_pow two_ne_zero
  rw [sum_integral_norm_deriv_sq_eq_schwartzMap, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hiA.const_mul _) (hiB.const_mul _)]
  calc -(∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x).re
      ≤ ‖∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x‖ := by
        have := Complex.abs_re_le_norm (∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x)
        linarith [neg_abs_le (∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x).re]
    _ ≤ ∫ x, ‖(starRingEnd ℂ) (ψ x) * Δ ψ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (s / 2 * ‖Δ ψ x‖ ^ 2 + (2 * s)⁻¹ * ‖ψ x‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          ((hiA.const_mul _).add (hiB.const_mul _)) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul, RCLike.norm_conj]
        rw [mul_inv]
        linarith [two_mul_le_add_mul_sq (a := ‖Δ ψ x‖) (b := ‖ψ x‖) hs]

end Space
