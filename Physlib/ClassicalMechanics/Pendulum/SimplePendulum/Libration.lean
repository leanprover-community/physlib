/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Libration of the nonlinear pendulum
The first bottom crossing and least positive period of an exact swing released from rest.

## i. Overview

Write `A` for the release angle in radians, with `0 < A < π`, and `k = sin (A / 2)`.
The substitution `sin (θ / 2) = k sin u` removes the singularity of the time integral at
the turning point. The transformed integrand is continuous even at the endpoints.
The elliptic integral uses the parameter `k²`.

The clock is strictly increasing onto the real line. Its inverse gives a smooth phase
for every time, decreasing from `π / 2` at release to zero at the first bottom crossing.
We check the nonlinear equation directly and apply uniqueness. One full revolution of the
phase restores the release angle, and no earlier positive time does.

## ii. Key results

- `quarterPeriod_integral` evaluates the descent integral as one quarter of the period formula.
- `intervalIntegrable_descent` proves convergence at the release angle.
- `ellipticClock_add_pi` computes the elapsed time for a half-turn.
- `hasDerivAt_librationSpeed` verifies the nonlinear equation in real time.
- `isSolution_libration` and `eq_libration_of_rest` give global existence and uniqueness.
- `first_zero_of_rest` identifies the first bottom crossing with the quarter period.
- `isLeast_period_of_rest` proves the exact nonlinear period and its minimality.

## iii. Table of contents

- A. The quarter-period substitution
- B. The elliptic clock
- C. Inverting the clock
- D. The solution released from rest
- E. First passage to the bottom
- F. The least positive period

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
    (continuous_iff_continuousAt.2 fun u => (hasDerivAt_swingAngle hk u).continuousAt).continuousOn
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

/-!
## B. The elliptic clock
-/

/-- Dimensionless time measured from a bottom crossing in the direction of increasing phase. -/
def ellipticClock (k u : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..u, (1 - k ^ 2 * sin y ^ 2) ^ (-(1 / 2 : ℝ))

lemma ellipticClock_zero (k : ℝ) : ellipticClock k 0 = 0 := by simp [ellipticClock]

lemma ellipticClock_top (k : ℝ) : ellipticClock k (π / 2) = completeEllipticK (k ^ 2) := rfl

lemma hasDerivAt_ellipticClock (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (ellipticClock k) (√(1 - k ^ 2 * sin u ^ 2))⁻¹ u := by
  have hc := continuous_completeEllipticK_integrand hk
  rw [sqrt_eq_rpow, ← rpow_neg (completeEllipticK_radicand_pos hk u).le]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt

lemma ellipticClock_strictMono (hk : k ^ 2 < 1) : StrictMono (ellipticClock k) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hasDerivAt_ellipticClock hk u).deriv]
  exact inv_pos.mpr (sqrt_pos.mpr (completeEllipticK_radicand_pos hk u))

/-- The clock covers all times since its rate is at least one. -/
lemma ellipticClock_surjective (hk : k ^ 2 < 1) : Function.Surjective (ellipticClock k) := by
  have hd (u : ℝ) := (hasDerivAt_ellipticClock hk u).sub (hasDerivAt_id' u)
  have hm : Monotone (fun u => ellipticClock k u - u) := by
    apply monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv, sub_nonneg, one_le_inv₀
      (sqrt_pos.mpr (completeEllipticK_radicand_pos hk u)), sqrt_le_one]
    exact sub_le_self _ (by positivity)
  have hc : Continuous (ellipticClock k) := continuous_iff_continuousAt.mpr
    fun u => (hasDerivAt_ellipticClock hk u).continuousAt
  intro y
  have hlo := hm (neg_nonpos.mpr (abs_nonneg y))
  have hhi := hm (abs_nonneg y)
  simp only [ellipticClock_zero] at hlo hhi
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg y)) hc.continuousOn
    (show y ∈ Icc (ellipticClock k (-|y|)) (ellipticClock k |y|) from
      ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
  exact ⟨u, hu⟩

/-- Each half-turn advances the clock by two complete elliptic integrals. -/
lemma ellipticClock_add_pi (hk : k ^ 2 < 1) (u : ℝ) :
    ellipticClock k (u + π) = ellipticClock k u + 2 * completeEllipticK (k ^ 2) := by
  have hsym (a : ℝ) (ha : ∀ t, sin (a - t) ^ 2 = sin t ^ 2) (t : ℝ) :
      ellipticClock k (a - t) + ellipticClock k t = 2 * ellipticClock k (a / 2) := by
    have hd (y : ℝ) :
        HasDerivAt (fun z => ellipticClock k (a - z) + ellipticClock k z) 0 y := by
      have h := ((hasDerivAt_ellipticClock hk (a - y)).comp_const_sub a y).add
        (hasDerivAt_ellipticClock hk y)
      rw [ha, neg_add_cancel] at h
      exact h
    have h := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) t (a / 2)
    rw [show a - a / 2 = a / 2 by ring, ← two_mul] at h
    exact h
  have h₀ := hsym 0 (by intro t; simp) u
  have hπ := hsym π (by intro t; rw [sin_pi_sub]) (-u)
  rw [zero_sub, zero_div, ellipticClock_zero] at h₀
  rw [sub_neg_eq_add, add_comm π, ellipticClock_top] at hπ
  linarith

/-!
## C. Inverting the clock
-/

open scoped ContDiff

variable (S : SimplePendulum)

/-- Phase at real time `t`, starting at the upper turning point and decreasing. -/
def swingPhase (hk : k ^ 2 < 1) (t : ℝ) : ℝ :=
  (StrictMono.orderIsoOfSurjective _ (ellipticClock_strictMono hk)
    (ellipticClock_surjective hk)).symm (completeEllipticK (k ^ 2) - S.ω * t)

lemma ellipticClock_swingPhase (hk : k ^ 2 < 1) (t : ℝ) :
    ellipticClock k (S.swingPhase hk t) = completeEllipticK (k ^ 2) - S.ω * t :=
  (StrictMono.orderIsoOfSurjective _ (ellipticClock_strictMono hk)
    (ellipticClock_surjective hk)).apply_symm_apply _

lemma swingPhase_zero (hk : k ^ 2 < 1) : S.swingPhase hk 0 = π / 2 := by
  apply (ellipticClock_strictMono hk).injective
  rw [ellipticClock_swingPhase, ellipticClock_top, mul_zero, sub_zero]

lemma swingPhase_strictAnti (hk : k ^ 2 < 1) : StrictAnti (S.swingPhase hk) := by
  intro s t hst
  apply (ellipticClock_strictMono hk).lt_iff_lt.mp
  rw [ellipticClock_swingPhase, ellipticClock_swingPhase]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hst S.ω_pos) _

/-- The phase equation is regular even at the two turning points. -/
lemma hasDerivAt_swingPhase (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (S.swingPhase hk) (-S.ω * √(1 - k ^ 2 * sin (S.swingPhase hk t) ^ 2)) t := by
  let F := StrictMono.orderIsoOfSurjective _ (ellipticClock_strictMono hk)
    (ellipticClock_surjective hk)
  let y := completeEllipticK (k ^ 2) - S.ω * t
  have hi := HasDerivAt.of_local_left_inverse (F.symm.continuous.continuousAt (x := y))
    (hasDerivAt_ellipticClock hk (F.symm y))
    (inv_ne_zero (sqrt_pos.mpr (completeEllipticK_radicand_pos hk _)).ne')
    (Filter.Eventually.of_forall fun z => F.apply_symm_apply z)
  have ht := ((hasDerivAt_id' t).const_mul S.ω).const_sub (completeEllipticK (k ^ 2))
  convert! hi.comp t ht using 1
  rw [inv_inv, mul_one, mul_comm]
  rfl

lemma swingPhase_contDiff (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (S.swingPhase hk) := by
  have hd := S.hasDerivAt_swingPhase hk
  have hf : Differentiable ℝ (S.swingPhase hk) := fun t => (hd t).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa using hf.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hf, by simp, ?_⟩
    rw [show deriv (S.swingPhase hk) = _ from funext fun t => (hd t).deriv]
    exact contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul
      (ih.sin.pow 2))).sqrt fun t => (completeEllipticK_radicand_pos hk _).ne')

/-- Exact scalar angle as a function of real time. -/
def librationAngle (hk : k ^ 2 < 1) (t : ℝ) : ℝ := swingAngle k (S.swingPhase hk t)

/-- Angular velocity of the exact motion. -/
def librationSpeed (hk : k ^ 2 < 1) (t : ℝ) : ℝ := -2 * S.ω * k * cos (S.swingPhase hk t)

lemma hasDerivAt_librationAngle (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (S.librationAngle hk) (S.librationSpeed hk t) t := by
  have hd := (sqrt_pos.mpr (completeEllipticK_radicand_pos hk (S.swingPhase hk t))).ne'
  convert! (hasDerivAt_swingAngle hk _).comp t (S.hasDerivAt_swingPhase hk t) using 1
  rw [librationSpeed]
  field_simp

/-- The exact angular acceleration obeys the nonlinear equation, including at release. -/
lemma hasDerivAt_librationSpeed (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (S.librationSpeed hk) (-(S.ω ^ 2 * sin (S.librationAngle hk t))) t := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (swing_lt_one hk (S.swingPhase hk t))
  convert! (S.hasDerivAt_swingPhase hk t).cos.const_mul (-2 * S.ω * k) using 1
  rw [librationAngle, swingAngle, sin_two_mul, sin_arcsin hl.le hu.le, cos_arcsin, mul_pow]
  ring

/-!
## D. The solution released from rest
-/

open Time

/-- The exact nonlinear swing, starting at rest with modulus `k`. -/
def libration (hk : k ^ 2 < 1) (t : Time) : EuclideanSpace ℝ (Fin 1) :=
  S.librationAngle hk (toRealCLE t) • EuclideanSpace.single 0 1

lemma libration_apply (hk : k ^ 2 < 1) (t : Time) :
    S.libration hk t 0 = S.librationAngle hk (toRealCLE t) := by
  simp [libration]

lemma deriv_libration (hk : k ^ 2 < 1) (t : Time) :
    ∂ₜ (S.libration hk) t =
      S.librationSpeed hk (toRealCLE t) • EuclideanSpace.single 0 1 :=
  deriv_comp_toRealCLE_of_hasDerivAt
    (fun s => S.librationAngle hk s • EuclideanSpace.single 0 1) t _
    ((S.hasDerivAt_librationAngle hk _).smul_const _)

/-- The inverse elliptic clock gives a smooth global solution of the full equation of motion. -/
lemma isSolution_libration (hk : k ^ 2 < 1) : S.IsSolution (S.libration hk) := by
  constructor
  · have hs : ContDiff ℝ ∞ (S.librationAngle hk) := by
      rw [contDiff_infty_iff_deriv]
      refine ⟨fun t => (S.hasDerivAt_librationAngle hk t).differentiableAt, ?_⟩
      rw [show _root_.deriv (S.librationAngle hk) = S.librationSpeed hk from
        funext fun t => (S.hasDerivAt_librationAngle hk t).deriv]
      exact contDiff_const.mul (S.swingPhase_contDiff hk).cos
    exact (hs.comp toRealCLE.contDiff).smul contDiff_const
  rw [S.equationOfMotion_iff_scalar]
  intro t
  rw [show ∂ₜ (S.libration hk) = _ from funext (S.deriv_libration hk)]
  have ha := deriv_comp_toRealCLE_of_hasDerivAt
    (fun s => S.librationSpeed hk s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) t _
    ((S.hasDerivAt_librationSpeed hk _).smul_const _)
  rw [ha, libration_apply]
  simp

lemma libration_initial (hA : |A| < π) :
    S.libration (sin_half_sq_lt_one hA) 0 0 = A := by
  rw [libration_apply, map_zero, librationAngle, swingPhase_zero, swingAngle_top hA]

lemma deriv_libration_zero (hk : k ^ 2 < 1) : ∂ₜ (S.libration hk) 0 = 0 := by
  simp [S.deriv_libration, librationSpeed, swingPhase_zero]

/-- Every solution released from rest below the inverted position agrees with the
inverse-clock construction. -/
lemma eq_libration_of_rest {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (hx : θ 0 0 = A) (hv : ∂ₜ θ 0 = 0) (hA : |A| < π) :
    θ = S.libration (sin_half_sq_lt_one hA) := by
  apply h.eq_of_initial (S.isSolution_libration _)
  · ext i
    fin_cases i
    exact hx.trans (S.libration_initial hA).symm
  · exact hv.trans (S.deriv_libration_zero _).symm

/-!
## E. First passage to the bottom
-/

variable {θ : Time → EuclideanSpace ℝ (Fin 1)}

lemma omega_mul_periodFormula (A : ℝ) :
    S.ω * S.periodFormula A = 4 * completeEllipticK (sin (A / 2) ^ 2) := by
  rw [periodFormula, ← S.inverse_ω_sq, sqrt_inv, sqrt_sq S.ω_pos.le]
  field_simp [S.ω_ne_zero]

lemma swingPhase_quarter (hA : |A| < π) :
    S.swingPhase (sin_half_sq_lt_one hA) (S.periodFormula A / 4) = 0 := by
  apply (ellipticClock_strictMono (sin_half_sq_lt_one hA)).injective
  rw [ellipticClock_swingPhase, ellipticClock_zero, ← mul_div_assoc, omega_mul_periodFormula]
  ring

/-- The motion from the positive turning point to the bottom is strictly decreasing. -/
lemma strictAntiOn_descent (h : S.IsSolution θ) (hx : θ 0 0 = A) (hv : ∂ₜ θ 0 = 0)
    (h₀ : 0 < A) (hπ : A < π) :
    StrictAntiOn (fun t : ℝ => θ (t : Time) 0) (Icc 0 (S.periodFormula A / 4)) := by
  have hA : |A| < π := by rwa [abs_of_pos h₀]
  have hk := sin_half_sq_lt_one hA
  have hpos : 0 < sin (A / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm := S.swingPhase_strictAnti hk
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (S.periodFormula A / 4)) :
      S.swingPhase hk t ∈ Icc (-(π / 2)) (π / 2) := by
    have hl := hm.antitone ht.2
    have hu := hm.antitone ht.1
    rw [S.swingPhase_quarter hA] at hl
    rw [S.swingPhase_zero] at hu
    exact ⟨le_trans (by linarith [pi_pos]) hl, hu⟩
  rw [S.eq_libration_of_rest h hx hv hA]
  intro s hs t ht hst
  simp only [libration_apply, librationAngle, swingAngle]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply strictMonoOn_arcsin (abs_le.mp (swing_lt_one hk _).le)
    (abs_le.mp (swing_lt_one hk _).le)
  exact mul_lt_mul_of_pos_left (strictMonoOn_sin (hmem t ht) (hmem s hs) (hm hst)) hpos

/-- The first positive time the pendulum reaches the bottom is one quarter of the period
formula, equivalently the descent integral in `quarterPeriod_integral`. -/
lemma first_zero_of_rest (h : S.IsSolution θ) (hx : θ 0 0 = A) (hv : ∂ₜ θ 0 = 0)
    (h₀ : 0 < A) (hπ : A < π) :
    IsLeast {t : ℝ | 0 < t ∧ θ (t : Time) 0 = 0} (S.periodFormula A / 4) := by
  have hA : |A| < π := by rwa [abs_of_pos h₀]
  have hp := div_pos (S.periodFormula_pos (sin_half_sq_lt_one hA)) (by norm_num : (0 : ℝ) < 4)
  have hz : θ ((S.periodFormula A / 4 : ℝ) : Time) 0 = 0 := by
    rw [S.eq_libration_of_rest h hx hv hA, libration_apply, librationAngle]
    change swingAngle _ (S.swingPhase _ (S.periodFormula A / 4)) = 0
    rw [S.swingPhase_quarter hA]
    simp [swingAngle]
  refine ⟨⟨hp, hz⟩, ?_⟩
  rintro t ⟨ht, he⟩
  by_contra! hlt
  exact (S.strictAntiOn_descent h hx hv h₀ hπ ⟨ht.le, hlt.le⟩ ⟨hp.le, le_rfl⟩ hlt).ne
    (hz.trans he.symm)

/-!
## F. The least positive period
-/

/-- A full period decreases the auxiliary phase by one revolution. -/
lemma swingPhase_add_period (hA : |A| < π) (t : ℝ) :
    S.swingPhase (sin_half_sq_lt_one hA) (t + S.periodFormula A) =
      S.swingPhase (sin_half_sq_lt_one hA) t - 2 * π := by
  have hk := sin_half_sq_lt_one hA
  apply (ellipticClock_strictMono hk).injective
  have step (u : ℝ) : ellipticClock (sin (A / 2)) (u - 2 * π) =
      ellipticClock (sin (A / 2)) u - 4 * completeEllipticK (sin (A / 2) ^ 2) := by
    have h := ellipticClock_add_pi hk (u - 2 * π + π)
    rw [show u - 2 * π + π + π = u by ring, ellipticClock_add_pi hk] at h
    linarith
  rw [step, ellipticClock_swingPhase, ellipticClock_swingPhase, mul_add, omega_mul_periodFormula]
  ring

/-- The exact nonlinear pendulum returns after the time given by the elliptic integral. -/
lemma periodic_of_rest (h : S.IsSolution θ) (hx : θ 0 0 = A) (hv : ∂ₜ θ 0 = 0)
    (hA : |A| < π) : Function.Periodic θ (S.periodFormula A : Time) := by
  rw [S.eq_libration_of_rest h hx hv hA]
  intro t
  rw [libration, libration, map_add]
  change S.librationAngle _ (toRealCLE t + S.periodFormula A) • _ = _
  rw [librationAngle, librationAngle, S.swingPhase_add_period hA, swingAngle, swingAngle,
    sin_sub_two_pi]

/-- The exact period of the nonlinear simple pendulum released from rest at amplitude
`0 < A < π` is `4 √(ℓ/g) K(sin²(A/2))`. This is the least positive period of the angle. -/
theorem isLeast_period_of_rest (h : S.IsSolution θ) (hx : θ 0 0 = A) (hv : ∂ₜ θ 0 = 0)
    (h₀ : 0 < A) (hπ : A < π) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic θ (T : Time)} (S.periodFormula A) := by
  have hA : |A| < π := by rwa [abs_of_pos h₀]
  have hk := sin_half_sq_lt_one hA
  refine ⟨⟨S.periodFormula_pos hk, S.periodic_of_rest h hx hv hA⟩, ?_⟩
  rintro T ⟨hT, hp⟩
  by_contra! hlt
  have hret : θ (T : Time) 0 = A := by
    have h0 := hp 0
    rw [zero_add] at h0
    rw [h0, hx]
  rw [S.eq_libration_of_rest h hx hv hA, libration_apply, librationAngle] at hret
  let u := S.swingPhase hk T
  have hu : sin u = 1 := by
    have hs : 2 * arcsin (sin (A / 2) * sin u) = A := hret
    obtain ⟨hl, hr⟩ := abs_lt.mp (swing_lt_one hk u)
    have he := sin_arcsin hl.le hr.le
    rw [show arcsin (sin (A / 2) * sin u) = A / 2 by linarith] at he
    have hpos : 0 < sin (A / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_left_cancel₀ hpos.ne' (he.symm.trans (mul_one _).symm)
  have hm := S.swingPhase_strictAnti hk
  have hupper : u < π / 2 := (hm hT).trans_eq (S.swingPhase_zero hk)
  have hlower : π / 2 - 2 * π < u := by
    have hstart := S.swingPhase_add_period hA 0
    rw [zero_add, swingPhase_zero] at hstart
    exact hstart.symm.trans_lt (hm hlt)
  have hc : cos (u - π / 2) = 1 := by rw [cos_sub_pi_div_two, hu]
  have hz := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith [pi_pos])).mp hc
  linarith

end ClassicalMechanics.SimplePendulum
