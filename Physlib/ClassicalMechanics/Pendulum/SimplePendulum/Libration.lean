/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Libration of the nonlinear pendulum
The exact time of descent from rest to the bottom of a swing.

## i. Overview

Write `A` for the release angle in radians, with `0 < A < π`, and `k = sin (A / 2)`.
The substitution `sin (θ / 2) = k sin u` removes the singularity of the time integral at
the turning point. The transformed integrand is continuous even at the endpoints.
The elliptic integral uses the parameter `k²`.

## ii. Key results

- `quarterPeriod_integral` evaluates the descent integral as one quarter of the period formula.
- `intervalIntegrable_descent` proves convergence at the release angle.

## iii. Table of contents

- A. The quarter-period substitution

## iv. References

* Landau and Lifshitz, Mechanics, 3rd ed., §11, Problem 1. [ref: landau_mechanics]
-/

@[expose] public noncomputable section

open Real Set MeasureTheory

namespace ClassicalMechanics.SimplePendulum

/-!
## A. The quarter-period substitution
-/

/-- Angle of the pendulum at auxiliary phase `u`, with modulus `k`. -/
def swingAngle (k u : ℝ) : ℝ := 2 * arcsin (k * sin u)

variable {k A : ℝ}

private lemma swing_lt_one (hk : k ^ 2 < 1) (u : ℝ) : |k * sin u| < 1 := by
  rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one, sq_abs, mul_pow, one_pow]
  exact sub_pos.mp (completeEllipticK_radicand_pos hk u)

/-- The derivative of the angle with respect to the auxiliary phase. -/
lemma hasDerivAt_swingAngle (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (swingAngle k) (2 * k * cos u / √(1 - k ^ 2 * sin u ^ 2)) u := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (swing_lt_one hk u)
  have hd := (hasDerivAt_arcsin hl.ne' hu.ne).comp u ((hasDerivAt_sin u).const_mul k)
  convert! hd.const_mul 2 using 1
  rw [mul_pow]
  ring

private lemma swingAngle_top (hA : |A| < π) : swingAngle (sin (A / 2)) (π / 2) = A := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hA
  rw [swingAngle, sin_pi_div_two, mul_one, arcsin_sin (by linarith) (by linarith)]
  ring

private lemma cos_swingAngle_sub (hA : |A| < π) (u : ℝ) :
    cos (swingAngle (sin (A / 2)) u) - cos A = 2 * (sin (A / 2) * cos u) ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (swing_lt_one (sin_half_sq_lt_one hA) u)
  have hc (y : ℝ) : cos (2 * y) = 1 - 2 * sin y ^ 2 := by
    rw [cos_two_mul']
    linarith [sin_sq_add_cos_sq y]
  have h := hc (A / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  rw [swingAngle, hc, sin_arcsin hl.le hu.le, h]
  linear_combination -2 * sin (A / 2) ^ 2 * Real.sin_sq_add_cos_sq u

/-- Substitution in the energy integral. Only the interior needs a pointwise cancellation,
since the endpoint where the speed vanishes has measure zero. -/
lemma descent_integral_eq (h₀ : 0 < A) (hπ : A < π) :
    (∫ θ in (0 : ℝ)..A, 1 / √(2 * (cos θ - cos A))) = completeEllipticK (sin (A / 2) ^ 2) := by
  have hA : |A| < π := by rwa [abs_of_pos h₀]
  let k := sin (A / 2)
  have hk : k ^ 2 < 1 := sin_half_sq_lt_one hA
  have hk₀ : 0 < k := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc (u : ℝ) (hu : u ∈ uIoo 0 (π / 2)) : 0 < cos u := by
    rw [uIoo_of_lt (by positivity : (0 : ℝ) < π / 2)] at hu
    exact cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu.2⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := π / 2) (g := fun θ => 1 / √(2 * (cos θ - cos A)))
    (continuous_iff_continuousAt.2 (fun u => (hasDerivAt_swingAngle hk u).continuousAt)).continuousOn
    (fun u _ => hasDerivAt_swingAngle hk u)
    (fun u hu => div_nonneg (by have := hc u hu; positivity) (sqrt_nonneg _))
  rw [show swingAngle k 0 = 0 by simp [swingAngle], swingAngle_top hA] at hsub
  rw [← hsub, completeEllipticK_def]
  apply intervalIntegral.integral_congr_uIoo
  intro u hu
  have hcu := hc u hu
  have hd := completeEllipticK_radicand_pos hk u
  simp only [Function.comp_apply]
  rw [cos_swingAngle_sub hA u, rpow_neg hd.le, ← sqrt_eq_rpow]
  rw [show 2 * (2 * (k * cos u) ^ 2) = (2 * k * cos u) ^ 2 by ring,
    sqrt_sq (by positivity)]
  field_simp

/-- The singularity at the turning point is integrable. -/
lemma intervalIntegrable_descent (h₀ : 0 < A) (hπ : A < π) :
    IntervalIntegrable (fun θ => 1 / √(2 * (cos θ - cos A))) volume 0 A := by
  by_contra hn
  have hp := completeEllipticK_pos (sin_half_sq_lt_one (by rwa [abs_of_pos h₀] : |A| < π))
  exact hp.ne' ((descent_integral_eq h₀ hπ).symm.trans (intervalIntegral.integral_undef hn))

/-- The angular energy integral, in units of time, equals a quarter of the period formula. -/
lemma quarterPeriod_integral (S : SimplePendulum) (h₀ : 0 < A) (hπ : A < π) :
    √(S.ℓ / S.g) * (∫ θ in (0 : ℝ)..A, 1 / √(2 * (cos θ - cos A))) =
      S.periodFormula A / 4 := by
  rw [descent_integral_eq h₀ hπ, periodFormula]
  ring

end ClassicalMechanics.SimplePendulum
