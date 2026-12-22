/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The momentum transfer in Coulomb scattering

The loss of parallel momentum in a Coulomb collision and the Coulomb logarithm.

## i. Overview

In a Coulomb collision with impact parameter `b` the relative velocity is deflected by the angle
`χ` with `tan (χ / 2) = b₉₀ / b`, where `b₉₀` is the impact parameter for a deflection by a right
angle. For particles of charges `q_a` and `q_b`, reduced mass `μ` and relative speed `u`, in SI
units, `b₉₀ = |q_a q_b| / (4 π ε₀ μ u²)`; the deflection is the same for attraction and repulsion.
This module takes `b₉₀` as given and treats the deflection as a function of the impact parameter.
The component of the momentum along the initial direction decreases by the fraction
`1 - cos χ`. The cross section for the transfer of momentum is the integral of `2 π b (1 - cos χ)`.

The integral over impact parameters between `b₁` and `b₂` is
`2 π b₉₀² log ((b₂² + b₉₀²) / (b₁² + b₉₀²))`. It diverges logarithmically for large `b₂`. In a
plasma the upper cutoff is of the order of the Debye length, which is a separate physical input. For
`b₉₀ ≤ b₁` the leading logarithmic approximation `4 π b₉₀² log (b₂ / b₁)` has an error of at most
`2 π b₉₀² (b₉₀ / b₁)²`.

## ii. Key results

- `ClassicalMechanics.coulombDeflection` : The deflection angle.
- `ClassicalMechanics.one_sub_cos_coulombDeflection` : The fraction of the momentum that is lost.
- `ClassicalMechanics.momentumTransferCrossSection` : The cross section with cutoffs.
- `ClassicalMechanics.momentumTransferCrossSection_eq` : Its value.
- `ClassicalMechanics.tendsto_momentumTransferCrossSection` : The divergence for large impact
  parameters.
- `ClassicalMechanics.momentumTransferCrossSection_bounds` : The leading logarithmic approximation.

## iii. Table of contents

- A. The deflection
- B. The cross section
- C. The logarithmic approximation

## iv. References

* R. Fitzpatrick, Plasma Physics: An Introduction, second edition, CRC Press, 2022: the
  deflection law `cot (χ / 2) = 4 π ε₀ μ u² b / (q_a q_b)` in Section 3.6, equation (3.64) on
  page 52; the cross section `2 π b db` of an annulus of impact parameters in Section 3.7, page 53;
  and the Coulomb logarithm `ln (b_max / b_min)` in Section 3.8, equations (3.83) to (3.86) on
  page 55. [ref: fitzpatrick_2022]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas, Cambridge University
  Press, 2002: the small-angle deflection, the cutoffs of the impact parameter and the Coulomb
  logarithm in Section 1.1, equations (1.2) and (1.3) on pages 3 and 4; and the change
  `u (cos α - 1)` of the parallel relative velocity in Section 3.1, equation (3.8) on page 26.
  [ref: helander_sigmar_2002]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 34, for the Coulomb
  logarithm in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics

open Filter Topology

/-!

## A. The deflection

-/

/-- The deflection angle `2 arctan (b₉₀ / b)` at the impact parameter `b`. -/
noncomputable def coulombDeflection (b₉₀ b : ℝ) : ℝ := 2 * Real.arctan (b₉₀ / b)

/-- The tangent of half the deflection angle. -/
lemma tan_coulombDeflection_div_two (b₉₀ b : ℝ) :
    Real.tan (coulombDeflection b₉₀ b / 2) = b₉₀ / b := by
  rw [coulombDeflection, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]

/-- The deflection at the impact parameter `b₉₀` is a right angle. -/
lemma coulombDeflection_self {b₉₀ : ℝ} (h : b₉₀ ≠ 0) : coulombDeflection b₉₀ b₉₀ = Real.pi / 2 := by
  rw [coulombDeflection, div_self h, Real.arctan_one]
  ring

/-- The fraction of the momentum along the initial direction that is lost. -/
lemma one_sub_cos_coulombDeflection (b₉₀ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    1 - Real.cos (coulombDeflection b₉₀ b) = 2 * b₉₀ ^ 2 / (b ^ 2 + b₉₀ ^ 2) := by
  have h1 : b ^ 2 + b₉₀ ^ 2 ≠ 0 := by positivity
  rw [coulombDeflection, Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-!

## B. The cross section

-/

/-- The cross section `∫ 2 π b (1 - cos χ) db` for the transfer of momentum by collisions with
impact parameters between `b₁` and `b₂`. -/
noncomputable def momentumTransferCrossSection (b₉₀ b₁ b₂ : ℝ) : ℝ :=
  ∫ b in b₁..b₂, 2 * Real.pi * b * (1 - Real.cos (coulombDeflection b₉₀ b))

/-- The momentum transfer cross section in closed form. -/
lemma momentumTransferCrossSection_eq {b₉₀ : ℝ} (h : b₉₀ ≠ 0) (b₁ b₂ : ℝ) :
    momentumTransferCrossSection b₉₀ b₁ b₂ =
      2 * Real.pi * b₉₀ ^ 2 * Real.log ((b₂ ^ 2 + b₉₀ ^ 2) / (b₁ ^ 2 + b₉₀ ^ 2)) := by
  have hpos (b : ℝ) : 0 < b ^ 2 + b₉₀ ^ 2 := by positivity
  have hint (b : ℝ) : 2 * Real.pi * b * (1 - Real.cos (coulombDeflection b₉₀ b)) =
      2 * Real.pi * b₉₀ ^ 2 * (2 * b / (b ^ 2 + b₉₀ ^ 2)) := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [one_sub_cos_coulombDeflection b₉₀ hb]
      ring
  have hd (b : ℝ) : HasDerivAt (fun b => Real.log (b ^ 2 + b₉₀ ^ 2))
      (2 * b / (b ^ 2 + b₉₀ ^ 2)) b := by
    have h1 : HasDerivAt (fun b => b ^ 2 + b₉₀ ^ 2) (2 * b) b := by
      simpa using (hasDerivAt_pow 2 b).add_const (b₉₀ ^ 2)
    exact h1.log (hpos b).ne'
  simp only [momentumTransferCrossSection, hint]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun b _ => hd b) (Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop)
      fun b => (hpos b).ne') _ _), Real.log_div (hpos b₂).ne' (hpos b₁).ne']

/-- The cross section diverges for large impact parameters. -/
lemma tendsto_momentumTransferCrossSection {b₉₀ : ℝ} (h : b₉₀ ≠ 0) (b₁ : ℝ) :
    Tendsto (momentumTransferCrossSection b₉₀ b₁) atTop atTop := by
  rw [funext fun b₂ => momentumTransferCrossSection_eq h b₁ b₂]
  have h0 : 0 < 2 * Real.pi * b₉₀ ^ 2 := by positivity
  have h1 : 0 < b₁ ^ 2 + b₉₀ ^ 2 := by positivity
  exact (Real.tendsto_log_atTop.comp ((tendsto_atTop_add_const_right _ _
    (tendsto_pow_atTop two_ne_zero)).atTop_div_const h1)).const_mul_atTop h0

/-!

## C. The logarithmic approximation

-/

/-- The leading logarithmic approximation exceeds the cross section by at most
`2 π b₉₀² (b₉₀ / b₁)²`. -/
lemma momentumTransferCrossSection_bounds {b₉₀ b₁ b₂ : ℝ} (h : b₉₀ ≠ 0) (h₁ : 0 < b₁)
    (h₂ : b₁ ≤ b₂) :
    4 * Real.pi * b₉₀ ^ 2 * Real.log (b₂ / b₁) - 2 * Real.pi * b₉₀ ^ 2 * (b₉₀ / b₁) ^ 2 ≤
        momentumTransferCrossSection b₉₀ b₁ b₂ ∧
      momentumTransferCrossSection b₉₀ b₁ b₂ ≤ 4 * Real.pi * b₉₀ ^ 2 * Real.log (b₂ / b₁) := by
  have h₂' : 0 < b₂ := h₁.trans_le h₂
  have h0 : 0 < 2 * Real.pi * b₉₀ ^ 2 := by positivity
  have hfac {b : ℝ} (hb : 0 < b) : Real.log (b ^ 2 + b₉₀ ^ 2) =
      2 * Real.log b + Real.log (1 + (b₉₀ / b) ^ 2) := by
    rw [show b ^ 2 + b₉₀ ^ 2 = b ^ 2 * (1 + (b₉₀ / b) ^ 2) by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog : Real.log ((b₂ ^ 2 + b₉₀ ^ 2) / (b₁ ^ 2 + b₉₀ ^ 2)) = 2 * Real.log (b₂ / b₁) +
      (Real.log (1 + (b₉₀ / b₂) ^ 2) - Real.log (1 + (b₉₀ / b₁) ^ 2)) := by
    rw [Real.log_div (by positivity) (by positivity), hfac h₁, hfac h₂',
      Real.log_div h₂'.ne' h₁.ne']
    ring
  have h3 : 0 ≤ Real.log (1 + (b₉₀ / b₂) ^ 2) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (b₉₀ / b₂)])
  have h4 : Real.log (1 + (b₉₀ / b₁) ^ 2) ≤ (b₉₀ / b₁) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (b₉₀ / b₁) ^ 2 by positivity)
    linarith
  have h5 : Real.log (1 + (b₉₀ / b₂) ^ 2) ≤ Real.log (1 + (b₉₀ / b₁) ^ 2) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_pow, div_pow]
    gcongr
  rw [momentumTransferCrossSection_eq h, hlog]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h4 h0.le, mul_nonneg h0.le h3]
  · nlinarith [mul_le_mul_of_nonneg_left h5 h0.le]

end ClassicalMechanics
