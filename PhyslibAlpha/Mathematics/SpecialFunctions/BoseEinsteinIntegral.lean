/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.NumberTheory.ZetaValues
/-!

# The Bose–Einstein integrals

## i. Overview

The integrals `∫ x^k / (e^x - 1) dx` over `x > 0` give the thermal averages of a gas of bosons with
zero chemical potential, such as black-body radiation or the sound waves in a crystal. Expanding
`1 / (e^x - 1)` in powers of `e^{-x}` and integrating term by term gives, for `k ≥ 1`, the sum
`k! ∑ 1 / n^(k+1)` over `n ≥ 1`, that is `k! ζ(k+1)`. For `k = 3` it is `π⁴ / 15`.

## ii. Key results

- `integral_pow_mul_exp_neg_natCast`: `∫ x^k e^{-(n+1) x} dx = k! / (n+1)^(k+1)`.
- `hasSum_integral_pow_div_exp_sub_one`: `∫ x^k / (e^x - 1) dx` is the sum of these terms.
- `integral_pow_three_div_exp_sub_one`: `∫ x³ / (e^x - 1) dx = π⁴ / 15`.

## iii. Table of contents

- A. The terms of the series
- B. The integral as a series
- C. The case `k = 3`

## iv. References

* David Tong, *Lectures on Statistical Physics*, Section 3.2 (Photons: Blackbody Radiation):
  https://www.damtp.cam.ac.uk/user/tong/statphys/three.pdf [ref: tong_statphys_quantum_gases]

-/

@[expose] public section

open MeasureTheory Real Set

/-!

## A. The terms of the series

-/

/-- The terms of the Bose–Einstein series, `∫ x^k e^{-(n+1) x} dx = k! / (n+1)^(k+1)`. -/
lemma integral_pow_mul_exp_neg_natCast (k n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * exp (-((n + 1 : ℝ) * x)) =
      k.factorial * (1 / ((n + 1 : ℕ) : ℝ) ^ (k + 1)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := n + 1) (by positivity)
    (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, rpow_natCast] at h
  rw [h, ← Nat.cast_add_one k, rpow_natCast, one_div_pow, mul_comm, Nat.cast_add_one n]

/-!

## B. The integral as a series

-/

/-- The Bose–Einstein integral `∫ x^k / (e^x - 1) dx` is `k! ∑ 1 / n^(k+1)`, for `k ≥ 1`. -/
lemma hasSum_integral_pow_div_exp_sub_one {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ => k.factorial * (1 / ((n + 1 : ℕ) : ℝ) ^ (k + 1)))
      (∫ x in Ioi (0 : ℝ), x ^ k / (exp x - 1)) := by
  have hterm (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      x ^ k / (exp x - 1) = ∑' n : ℕ, x ^ k * exp (-((n + 1 : ℝ) * x)) := by
    have hx' : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have h := ((hasSum_geometric_of_lt_one (exp_pos (-x)).le hx').mul_left
      (x ^ k * exp (-x))).tsum_eq
    have h1 : exp x - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
    calc x ^ k / (exp x - 1) = x ^ k * exp (-x) * (1 - exp (-x))⁻¹ := by
          rw [exp_neg]
          field_simp
      _ = _ := by
          rw [← h]
          refine tsum_congr fun n => ?_
          rw [mul_assoc, ← exp_natCast_mul, ← exp_add]
          ring_nf
  have hsummable : Summable fun n : ℕ => k.factorial * (1 / ((n + 1 : ℕ) : ℝ) ^ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by lia))).mul_left _
  have hnorm (n : ℕ) : ∫ x in Ioi (0 : ℝ), ‖x ^ k * exp (-((n + 1 : ℝ) * x))‖ =
      k.factorial * (1 / ((n + 1 : ℕ) : ℝ) ^ (k + 1)) := by
    rw [← integral_pow_mul_exp_neg_natCast]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    exact norm_of_nonneg (by positivity)
  rw [setIntegral_congr_fun measurableSet_Ioi hterm]
  have hint (n : ℕ) : IntegrableOn (fun x : ℝ => x ^ k * exp (-((n + 1 : ℝ) * x))) (Ioi 0) := by
    refine not_imp_comm.mp integral_undef ?_
    rw [integral_pow_mul_exp_neg_natCast]
    positivity
  have h := hasSum_integral_of_summable_integral_norm hint (hsummable.congr fun n => (hnorm n).symm)
  simpa only [integral_pow_mul_exp_neg_natCast] using h

/-!

## C. The case `k = 3`

-/

/-- The integral behind the Stefan–Boltzmann law, `∫ x³ / (e^x - 1) dx = 6 ζ(4) = π⁴ / 15`. -/
lemma integral_pow_three_div_exp_sub_one :
    ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) = π ^ 4 / 15 := by
  refine (hasSum_integral_pow_div_exp_sub_one three_ne_zero).unique ?_
  convert ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_four).mul_left 6 using 1
  · norm_num [Nat.factorial]
  · norm_num
    ring
