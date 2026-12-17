/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philippe Kevorkian, Jinzheng Li
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Physlib.Cosmology.FLRW.ReducedHubble
/-!

# The age of the universe

## i. Overview

Integrating `dt = da / (a H)` from `a = 0` to the present value of the scale factor, with
`H = H₀ E(a / a₀)` for a reduced Hubble function `E` (for instance `reducedHubble` of
`Physlib.Cosmology.FLRW.ReducedHubble`), gives the age of the universe
`t₀ = H₀⁻¹ ∫₀¹ dx / (x E(x))`. It is proportional to `1 / H₀`: the dimensionless integral depends
only on the shape of `E`.

The age is defined here for an arbitrary function `E`, as an interval integral; no convergence
is asserted.

## ii. Key results

- `age`: `t₀ = H₀⁻¹ ∫₀¹ dx / (x E(x))`.
- `age_eq`: `t₀ ∝ 1 / H₀`.
- `age_reducedHubble_einsteinDeSitter`: a universe of matter alone (`E(x) = x^(-3/2)`) has age
  `t₀ = 2 / (3 H₀)`.
- `age_reducedHubble_radiation`: a universe of radiation alone (`E(x) = x⁻²`) has age
  `t₀ = 1 / (2 H₀)`.

## iii. Table of contents

- A. The age of the universe
- B. Universes of a single component

## iv. References

* D. Tong, Lectures on Cosmology, §1.3.1. [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology.FLRW.FriedmannEquation

/-!

## A. The age of the universe

-/

/-- The age of the universe `t₀ = H₀⁻¹ ∫₀¹ dx / (x E(x))` for a reduced Hubble function `E`:
  the time elapsed since `a = 0`, obtained by integrating `dt = da / (a H)` with
  `H = H₀ E(a / a₀)` (interval integral; no convergence is asserted here). -/
noncomputable def age (H₀ : ℝ) (E : ℝ → ℝ) : ℝ :=
  (1 / H₀) * ∫ x in (0 : ℝ)..1, 1 / (x * E x)

/-- The age is proportional to `1 / H₀`. -/
lemma age_eq (H₀ : ℝ) (E : ℝ → ℝ) : age H₀ E = (1 / H₀) * age 1 E := by
  unfold age
  ring

/-!

## B. Universes of a single component

-/

/-- In a universe of matter alone (the Einstein-de Sitter universe), with reduced Hubble function
  `E(x) = x^(-3/2)`, the age of the universe is `t₀ = 2 / (3 H₀)`. -/
lemma age_reducedHubble_einsteinDeSitter (H₀ : ℝ) :
    age H₀ (reducedHubble 0 1 0 0) = 2 / (3 * H₀) := by
  have h : ∫ x in (0 : ℝ)..1, 1 / (x * reducedHubble 0 1 0 0 x) =
      ∫ x in (0 : ℝ)..1, x ^ (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp [reducedHubble, Real.zero_rpow]
    · simp only [reducedHubble, zero_add, one_mul, zero_mul, add_zero]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_one_add' hx0.le (by norm_num),
        one_div, ← Real.rpow_neg hx0.le]
      norm_num
  rw [age, h, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- In a universe of radiation alone, with reduced Hubble function `E(x) = x⁻²`, the age of the
  universe is `t₀ = 1 / (2 H₀)`. -/
lemma age_reducedHubble_radiation (H₀ : ℝ) :
    age H₀ (reducedHubble 0 0 1 0) = 1 / (2 * H₀) := by
  have h : ∫ x in (0 : ℝ)..1, 1 / (x * reducedHubble 0 0 1 0 x) = ∫ x in (0 : ℝ)..1, x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp [reducedHubble]
    · simp only [reducedHubble, zero_add, one_mul, zero_mul, add_zero]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_one_add' hx0.le (by norm_num),
        one_div, ← Real.rpow_neg hx0.le]
      norm_num
  rw [age, h, integral_id]
  norm_num

end Cosmology.FLRW.FriedmannEquation
