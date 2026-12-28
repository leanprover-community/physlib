/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Arctan identities

Elementary identities for `arctan` and square roots used by the quadratic chart transitions.

## i. Overview

The identities `sin (2 arctan (τ / σ)) = 2στ / (σ² + τ²)`, `σ √(1 + (τ/σ)²) = √(σ² + τ²)`, and
the sine and cosine components of `√(σ² + τ²)` at `arctan (τ / σ)` arise in the quadratic
coordinate change of the paraboloidal chart.

## ii. Key results

- `Real.sin_two_mul_arctan_div` : `sin (2 arctan (τ / σ)) = 2στ / (σ² + τ²)`.
- `Real.mul_sqrt_one_add_sq_div` : `σ √(1 + (τ/σ)²) = √(σ² + τ²)` for `σ > 0`.
- `Real.sqrt_mul_cos_arctan_div`, `Real.sqrt_mul_sin_arctan_div` : the cosine and sine
  components of `√(σ² + τ²)` at `arctan (τ / σ)` for `σ > 0`.

## iii. Table of contents

- A. Arctan identities

## iv. References

* NIST Digital Library of Mathematical Functions, Sec. 4.23 (inverse trigonometric functions).
  [ref: nist_dlmf]
-/

@[expose] public section

namespace Real

/-!

## A. Arctan identities

The identities in this section arise in the quadratic coordinate change of the paraboloidal
chart.

-/

/-- `sin (2 arctan (τ / σ)) = 2στ / (σ² + τ²)` for every real `σ` and `τ`. -/
lemma sin_two_mul_arctan_div (σ τ : ℝ) :
    sin (2 * arctan (τ / σ)) = 2 * σ * τ / (σ ^ 2 + τ ^ 2) := by
  have harg : sin (2 * arctan (τ / σ)) = 2 * (τ / σ) / (1 + (τ / σ) ^ 2) := by
    rw [sin_two_mul, sin_arctan, cos_arctan]
    have hpos : 0 < 1 + (τ / σ) ^ 2 := by nlinarith [sq_nonneg (τ / σ)]
    have hsqrt : 0 < sqrt (1 + (τ / σ) ^ 2) := sqrt_pos.2 hpos
    field_simp [hsqrt.ne']
    rw [sq_sqrt (show 0 ≤ 1 + τ ^ 2 / σ ^ 2 by positivity)]
  rw [harg]
  by_cases hσ : σ = 0
  · subst σ
    simp
  · have hsum : σ ^ 2 + τ ^ 2 ≠ 0 := by
      have hposσ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      nlinarith [sq_nonneg τ]
    field_simp [hσ, hsum]

/-- `σ √(1 + (τ / σ)²) = √(σ² + τ²)` for `σ > 0`. -/
lemma mul_sqrt_one_add_sq_div (σ τ : ℝ) (hσ : 0 < σ) :
    σ * sqrt (1 + (τ / σ) ^ 2) = sqrt (σ ^ 2 + τ ^ 2) := by
  have hden_pos : 0 < 1 + (τ / σ) ^ 2 := by nlinarith [sq_nonneg (τ / σ)]
  have hsqrt_den : 0 < sqrt (1 + (τ / σ) ^ 2) := sqrt_pos.2 hden_pos
  have hsq : (σ * sqrt (1 + (τ / σ) ^ 2)) ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [mul_pow, sq_sqrt hden_pos.le]
    have hdiv : 1 + (τ / σ) ^ 2 = (σ ^ 2 + τ ^ 2) / σ ^ 2 := by
      field_simp [hσ.ne']
    rw [hdiv]
    field_simp [hσ.ne']
  have hnonneg : 0 ≤ σ * sqrt (1 + (τ / σ) ^ 2) := by positivity
  calc
    σ * sqrt (1 + (τ / σ) ^ 2)
        = sqrt ((σ * sqrt (1 + (τ / σ) ^ 2)) ^ 2) := by
          rw [sqrt_sq_eq_abs, abs_of_nonneg hnonneg]
    _ = sqrt (σ ^ 2 + τ ^ 2) := by rw [hsq]

/-- `√(σ² + τ²) cos (arctan (τ / σ)) = σ` for `σ > 0`. -/
lemma sqrt_mul_cos_arctan_div (σ τ : ℝ) (hσ : 0 < σ) :
    sqrt (σ ^ 2 + τ ^ 2) * cos (arctan (τ / σ)) = σ := by
  have hden_pos : 0 < 1 + (τ / σ) ^ 2 := by nlinarith [sq_nonneg (τ / σ)]
  have hsqrt_den : 0 < sqrt (1 + (τ / σ) ^ 2) := sqrt_pos.2 hden_pos
  rw [cos_arctan, one_div, ← mul_sqrt_one_add_sq_div σ τ hσ]
  field_simp [hsqrt_den.ne']

/-- `√(σ² + τ²) sin (arctan (τ / σ)) = τ` for `σ > 0`. -/
lemma sqrt_mul_sin_arctan_div (σ τ : ℝ) (hσ : 0 < σ) :
    sqrt (σ ^ 2 + τ ^ 2) * sin (arctan (τ / σ)) = τ := by
  have hden_pos : 0 < 1 + (τ / σ) ^ 2 := by nlinarith [sq_nonneg (τ / σ)]
  have hsqrt_den : 0 < sqrt (1 + (τ / σ) ^ 2) := sqrt_pos.2 hden_pos
  rw [sin_arctan, ← mul_sqrt_one_add_sq_div σ τ hσ]
  field_simp [hσ.ne', hsqrt_den.ne']

end Real
