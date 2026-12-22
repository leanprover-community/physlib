/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!

# Moments of the speed in a Maxwellian

The moments of the speed in a Maxwellian.

## i. Overview

The moment `∫ |v - u|^p f dv` of a power of the speed relative to the mean velocity `u` is `n`
times the mean of `|v - u|^p`, where `n` is the number density. These moments are needed for
collision rates, fluxes to a wall and diffusion in stochastic magnetic fields. For a Maxwellian
with thermal speed `v_T = √(2 k_B T / m)` the integral over velocity space separates into an
integral over the unit sphere and a radial integral, which is a Gamma function. The moment of
order `p` is `n v_T ^ p Γ((p + 3) / 2) / Γ(3 / 2)`.

## ii. Key results

- `KineticTheory.integral_norm_pow_mul_maxwellian` : The moment of any order.
- `KineticTheory.integral_norm_pow_add_two_mul_maxwellian` : The recurrence between
  orders `p` and `p + 2`.
- `KineticTheory.integral_norm_mul_maxwellian` : The first moment `2 n v_T / √π`, so the
  mean speed is `2 v_T / √π`.

## iii. Table of contents

- A. The moment of any order
- B. The recurrence
- C. The mean speed

## iv. References

* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition,
  section 4.11, pages 70 to 72, for the mean speed and the mean square speed of a Maxwellian gas.
  [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory Module VelocityDistribution
open scoped Real

variable {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature} {n : ℝ}
  {u : EuclideanSpace ℝ (Fin 3)}

/-!

## A. The moment of any order

-/

/-- The integral of a power of the speed times a Gaussian over three-dimensional velocity space. -/
private lemma integral_norm_pow_mul_exp {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ^ p * Real.exp (-(‖w‖ ^ 2 / a ^ 2)) =
      3 / 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * a ^ (p + 3) *
        Real.Gamma ((p + 3) / 2) := by
  have hrad : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * (y ^ p * Real.exp (-(y ^ 2 / a ^ 2))) =
      a ^ (p + 3) * (1 / 2) * Real.Gamma ((p + 3) / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (p + 2 : ℕ)) (b := (a ^ 2)⁻¹)
      two_pos (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) (by positivity)
    have hpow : ((a ^ 2)⁻¹ : ℝ) ^ (-(((p + 2 : ℕ) : ℝ) + 1) / 2) = a ^ (p + 3) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le,
        ← Real.rpow_natCast a (p + 3)]
      congr 1
      push_cast
      ring
    have hG : (((p + 2 : ℕ) : ℝ) + 1) / 2 = (p + 3) / 2 := by
      push_cast
      ring
    rw [hpow, hG] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_ofNat]
    rw [pow_add, neg_mul, inv_mul_eq_div]
    ring
  rw [integral_fun_norm_addHaar volume fun y => y ^ p * Real.exp (-(y ^ 2 / a ^ 2))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul,
    nsmul_eq_mul, hrad]
  push_cast
  ring

include hm

/-- The moment of order `p` of the speed relative to the mean velocity of a Maxwellian is
`n v_T ^ p Γ((p + 3) / 2) / Γ(3 / 2)`. -/
lemma integral_norm_pow_mul_maxwellian (hT : 0 < (T : ℝ)) (p : ℕ) :
    ∫ v, ‖v - u‖ ^ p * maxwellian m kB T n u v =
      n * thermalSpeed m kB T ^ p * (Real.Gamma ((p + 3) / 2) / Real.Gamma (3 / 2)) := by
  set a := thermalSpeed m kB T with ha
  have hapos : 0 < a := thermalSpeed_pos hm kB T hT
  set V := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) with hV
  have key (c : ℝ) (p : ℕ) : ∫ v, ‖v - u‖ ^ p * maxwellian m kB T c u v =
      c / (√π * a) ^ 3 * (3 / 2 * V * a ^ (p + 3) * Real.Gamma ((p + 3) / 2)) := by
    rw [← integral_norm_pow_mul_exp hapos p, ← integral_const_mul,
      ← integral_sub_right_eq_self
        (fun w => c / (√π * a) ^ 3 * (‖w‖ ^ p * Real.exp (-(‖w‖ ^ 2 / a ^ 2)))) u]
    congr 1
    funext v
    rw [maxwellian_apply, ← ha]
    ring
  have hnorm : 1 / (√π * a) ^ 3 * (3 / 2 * V * a ^ 3 * Real.Gamma (3 / 2)) = 1 := by
    have h := key 1 0
    have hd : ∫ v, ‖v - u‖ ^ 0 * maxwellian m kB T 1 u v = 1 := by
      simpa [integral_eq_density (maxwellian m kB T 1 u)] using
        density_maxwellian hm kB (n := 1) (u := u) hT
    rw [hd] at h
    simpa using h.symm
  have hΓ : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [key, ← mul_div_assoc, eq_div_iff hΓ, pow_add]
  linear_combination (n * a ^ p * Real.Gamma ((p + 3) / 2)) * hnorm

/-!

## B. The recurrence

-/

/-- The moment of order `p + 2` is `(p + 3) v_T² / 2` times the moment of order `p`. -/
lemma integral_norm_pow_add_two_mul_maxwellian (hT : 0 < (T : ℝ)) (p : ℕ) :
    ∫ v, ‖v - u‖ ^ (p + 2) * maxwellian m kB T n u v =
      (p + 3) / 2 * thermalSpeed m kB T ^ 2 * ∫ v, ‖v - u‖ ^ p * maxwellian m kB T n u v := by
  rw [integral_norm_pow_mul_maxwellian hm kB hT, integral_norm_pow_mul_maxwellian hm kB hT]
  have h : (((p + 2 : ℕ) : ℝ) + 3) / 2 = (p + 3) / 2 + 1 := by
    push_cast
    ring
  rw [h, Real.Gamma_add_one (by positivity)]
  ring

/-!

## C. The mean speed

-/

/-- The integral of the speed relative to the mean velocity over a Maxwellian of density `n` is
`2 n v_T / √π`. The mean speed is therefore `2 v_T / √π`. -/
lemma integral_norm_mul_maxwellian (hT : 0 < (T : ℝ)) :
    ∫ v, ‖v - u‖ * maxwellian m kB T n u v = n * (2 * thermalSpeed m kB T / √π) := by
  have h := integral_norm_pow_mul_maxwellian hm kB (n := n) (u := u) hT 1
  have h2 : Real.Gamma (((1 : ℕ) + 3) / 2) = 1 := by
    rw [show (((1 : ℕ) : ℝ) + 3) / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have h3 : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  simp only [pow_one, h2, h3] at h
  rw [h]
  field_simp

end KineticTheory
