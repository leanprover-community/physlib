/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhyslibAlpha.Cosmology.Inflation.PowerRatio

/-!
# Power transferred by a weak turn

Match the perturbative transfer coefficient to the exact power spectrum.

## i. Overview

Hold the entropy frequency ρ fixed and positive. The perturbative expression
has two terms with opposite Boltzmann weights. Reflection reduces their sum with the
factorized term to the curvature of the exact power divided by four.

## ii. Key results

- `four_mul_transferCoefficient` simplifies the perturbative coefficient.
- `powerRatio_isLittleO` proves the expansion with a second-order Peano remainder.

## iii. Table of contents

- A. The perturbative coefficient
- B. Matching the exact spectrum

## iv. References

- Chen and Wang, [Quasi-Single Field Inflation with Large Mass](https://arxiv.org/pdf/1205.0160#page=5),
  Eqs. (2.10)–(2.12). [ref: chen2012]
- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S2.SS4),
  Eq. (28). [ref: wang2026]
-/

open Complex
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation
open PowerRatio
open Real (pi)

/-!
## A. The perturbative coefficient
-/

/-- The complementary Gamma argument in the perturbative transfer calculation. -/
def lowerArgument (ρ : ℝ) := (1 / 4 : ℂ) + imaginary ρ / 2

lemma trigamma_sum_re (ρ : ℝ) :
    (trigamma (upperArgument ρ)).re + (trigamma (lowerArgument ρ)).re =
      2 * pi^2 / Real.cosh (pi * ρ)^2 := by
  have e := trigamma_one_sub_add (z := lowerArgument ρ)
    (by norm_num [lowerArgument, imaginary]) (by norm_num [lowerArgument, imaginary])
  have s : sin (pi * lowerArgument ρ)^2 = (1 + (Real.sinh (pi * ρ) : ℂ) * I) / 2 := by
    have u := cos_two_mul' (pi * lowerArgument ρ)
    rw [show 2 * ((pi : ℂ) * lowerArgument ρ) = pi / 2 - (-(↑(pi * ρ) : ℂ)) * I by
          simp only [lowerArgument, imaginary, ofReal_mul]; ring,
      cos_pi_div_two_sub, sin_mul_I, sinh_neg, ← ofReal_sinh] at u
    linear_combination (sin_sq_add_cos_sq (pi * lowerArgument ρ) + u) / 2
  rw [show 1 - lowerArgument ρ = conj (upperArgument ρ) by
        simp [lowerArgument, upperArgument, imaginary, map_ofNat]; ring,
    trigamma_conj, s, div_div_eq_mul_div] at e
  rw [← conj_re (trigamma _), ← add_re, e, Real.cosh_sq]
  generalize Real.sinh (pi * ρ) = y
  rw [← ofReal_pow]
  simp only [div_re, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
  ring

/-- The sum of the two orderings of the power correction, in the convention
where the fractional change in power begins at twice this coefficient times ℓ². -/
def transferCoefficient (ρ : ℝ) : ℝ :=
  pi^2 / (4 * Real.cosh (pi * ρ)^2) +
    Real.exp (pi * ρ) / (16 * Real.sinh (pi * ρ)) *
      (trigamma (upperArgument ρ) - trigamma (lowerArgument ρ)).re -
    Real.exp (-(pi * ρ)) / (16 * Real.sinh (pi * ρ)) *
      (trigamma (conj (upperArgument ρ)) - trigamma (conj (lowerArgument ρ))).re

lemma four_mul_transferCoefficient {ρ : ℝ} (h : 0 < ρ) :
    4 * transferCoefficient ρ = (trigamma (upperArgument ρ)).re := by
  unfold transferCoefficient
  rw [trigamma_conj, trigamma_conj]
  simp only [sub_re, conj_re]
  have hn := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos h)).ne'
  have e := trigamma_sum_re ρ
  have u : Real.exp (pi * ρ) = 2 * Real.sinh (pi * ρ) + Real.exp (-(pi * ρ)) := by
    rw [Real.sinh_eq]
    ring
  rw [u]
  field_simp [hn, (Real.cosh_pos _).ne'] at e ⊢
  linear_combination -8 * Real.sinh (pi * ρ) * e

/-!
## B. Matching the exact spectrum
-/

/-- Derivatives of the exact power in terms of the transfer coefficient. -/
lemma powerRatio_derivatives_zero {ρ : ℝ} (h : 0 < ρ) :
    let R := powerRatio (imaginary ρ)
    R 0 = 1 ∧ HasDerivAt R 0 0 ∧ HasDerivAt (deriv R) (4 * transferCoefficient ρ) 0 := by
  rw [four_mul_transferCoefficient h]
  exact derivatives_zero ρ

open Asymptotics

/-- At fixed ρ > 0 the exact power is 1 + 2 C(ρ) ℓ² + o(ℓ²). -/
lemma powerRatio_isLittleO {ρ : ℝ} (h : 0 < ρ) :
    (fun x => powerRatio (imaginary ρ) x - (1 + 2 * transferCoefficient ρ * x^2)) =o[𝓝 0]
      fun x => x ^ 2 := by
  have hs := powerRatio_derivatives_zero h
  have e := taylor_isLittleO_univ (n := 2) (x₀ := 0) (PowerRatio.contDiff ρ)
  have ht (x : ℝ) : taylorWithinEval (powerRatio (imaginary ρ)) 2 Set.univ 0 x =
      1 + 2 * transferCoefficient ρ * x^2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_succ, hs.1, hs.2.1.deriv, hs.2.2.deriv]
    ring
  simpa only [ht, sub_zero] using e

end Cosmology.Inflation
