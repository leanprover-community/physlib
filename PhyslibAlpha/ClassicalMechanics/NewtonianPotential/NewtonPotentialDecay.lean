/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import PhyslibAlpha.ClassicalMechanics.NewtonianPotential.NewtonPotential
/-!

# Decay of the Newtonian potential

## i. Overview

For a Schwartz mass density `ρ` on `Space 3`, the Newtonian potential
`Φ(x) = -G ∫ ρ(y) / ‖x - y‖ dy` decays like `1 / ‖x‖`: the function `(1 + ‖x‖) |Φ(x)|` is
bounded. The proof writes `1 + ‖x‖ ≤ (1 + ‖y‖) + ‖x - y‖` inside the integral and bounds
`|f(y)| / ‖x - y‖` by an integrable function of `y - x` plus `|f(y)|`, here for the bounded
integrable function `f(y) = |ρ(y)| (1 + ‖y‖)`.

## ii. Key results

- `exists_one_add_norm_mul_abs_newtonPotential_le` : `(1 + ‖x‖) |Φ(x)|` is bounded.

## iii. Table of contents

- A. Decay of the Newtonian potential

## iv. References

- None.

-/

@[expose] public section

noncomputable section

namespace PhyslibAlpha.NewtonianPotential

open MeasureTheory Space Physlib
open scoped SchwartzMap

/-!

## A. Decay of the Newtonian potential

-/

/-- The Newtonian potential of a Schwartz density decays like `1 / ‖x‖`:
`(1 + ‖x‖) |Φ(x)|` is bounded. -/
lemma exists_one_add_norm_mul_abs_newtonPotential_le (G : ℝ) (ρ : 𝓢(Space 3, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space 3, (1 + ‖x‖) * |newtonPotential G ρ x| ≤ C := by
  set f : Space 3 → ℝ := fun y => |ρ y| * (1 + ‖y‖)
  set S := SchwartzMap.seminorm ℝ 0 0 ρ + SchwartzMap.seminorm ℝ 1 0 ρ
  have hS : ∀ y, |f y| ≤ S := fun y => by
    have h0 := SchwartzMap.norm_pow_mul_le_seminorm ℝ ρ 0 y
    have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ ρ 1 y
    simp only [pow_zero, one_mul, pow_one, Real.norm_eq_abs] at h0 h1
    rw [abs_of_nonneg (by positivity)]
    simp only [f]
    nlinarith
  have hf : Integrable f := by
    have h1 := SchwartzMap.integrable_pow_mul (μ := volume) ρ 1
    simp only [pow_one, Real.norm_eq_abs] at h1
    refine (ρ.integrable.abs.add h1).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, f]
    ring
  have hρ : Integrable (fun y : Space 3 => |ρ y|) := ρ.integrable.abs
  refine ⟨|G| * (S * 8 * (∫ z : Space 3, ‖z‖⁻¹ * ((1 + ‖z‖) ^ 3)⁻¹) + (∫ y, |f y|) +
    ∫ y, |ρ y|), ?_, fun x => ?_⟩
  · have : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
    have : 0 ≤ ∫ z : Space 3, ‖z‖⁻¹ * ((1 + ‖z‖) ^ 3)⁻¹ := integral_nonneg fun _ => by positivity
    have : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ => abs_nonneg _
    have : 0 ≤ ∫ y, |ρ y| := integral_nonneg fun _ => abs_nonneg _
    positivity
  have hpt : ∀ y, (1 + ‖x‖) * (|ρ y| * ‖x - y‖⁻¹) ≤ |f y| * ‖x - y‖⁻¹ + |ρ y| := fun y => by
    have hxy : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      simpa [add_comm] using norm_le_insert' x y
    have hr : ‖x - y‖ * ‖x - y‖⁻¹ ≤ 1 := by
      rcases eq_or_ne ‖x - y‖ 0 with h | h
      · simp [h]
      · simp [h]
    rw [abs_of_nonneg (by positivity : 0 ≤ f y)]
    simp only [f]
    have : 0 ≤ |ρ y| * ‖x - y‖⁻¹ := by positivity
    nlinarith [abs_nonneg (ρ y), inv_nonneg.mpr (norm_nonneg (x - y))]
  have hint : Integrable (fun y : Space 3 => |ρ y| * ‖x - y‖⁻¹) := by
    simpa using integrable_abs_mul_inv_norm_sub ρ.integrable
      (fun y => (SchwartzMap.norm_le_seminorm ℝ ρ y)) x
  calc (1 + ‖x‖) * |newtonPotential G ρ x|
      ≤ (1 + ‖x‖) * (|G| * ∫ y, |ρ y| * ‖x - y‖⁻¹) := by
        rw [newtonPotential_apply, abs_mul, abs_neg]
        gcongr
        calc |∫ y, ρ y * ‖x - y‖⁻¹| ≤ ∫ y, |ρ y * ‖x - y‖⁻¹| := abs_integral_le_integral_abs
          _ = ∫ y, |ρ y| * ‖x - y‖⁻¹ := by simp [abs_mul]
    _ = |G| * ∫ y, (1 + ‖x‖) * (|ρ y| * ‖x - y‖⁻¹) := by
        rw [integral_const_mul]; ring
    _ ≤ |G| * ∫ y, (|f y| * ‖x - y‖⁻¹ + |ρ y|) := by
        exact mul_le_mul_of_nonneg_left (integral_mono (hint.const_mul _)
          ((integrable_abs_mul_inv_norm_sub hf hS x).add hρ) hpt) (abs_nonneg G)
    _ ≤ |G| * (S * 8 * (∫ z : Space 3, ‖z‖⁻¹ * ((1 + ‖z‖) ^ 3)⁻¹) + (∫ y, |f y|) +
        ∫ y, |ρ y|) := by
        have hk : Integrable (fun y : Space 3 => ‖y - x‖⁻¹ * ((1 + ‖y - x‖) ^ 3)⁻¹) :=
          (PhyslibAlpha.Hydrogen.integrable_inv_norm_mul_one_add_norm_pow (d := 3) (by norm_num)
            (M := 3) le_rfl).comp_sub_right x
        have h1 : ∫ y, (|f y| * ‖x - y‖⁻¹ + |ρ y|) ≤
            ∫ y, (S * 8 * (‖y - x‖⁻¹ * ((1 + ‖y - x‖) ^ 3)⁻¹) + |f y| + |ρ y|) :=
          integral_mono ((integrable_abs_mul_inv_norm_sub hf hS x).add hρ)
            (((hk.const_mul _).add hf.abs).add hρ) fun y => by
              have := abs_mul_inv_norm_sub_le hS x y
              simp only
              linarith
        have h2 : ∫ y, (S * 8 * (‖y - x‖⁻¹ * ((1 + ‖y - x‖) ^ 3)⁻¹) + |f y| + |ρ y|) =
            S * 8 * (∫ z : Space 3, ‖z‖⁻¹ * ((1 + ‖z‖) ^ 3)⁻¹) + (∫ y, |f y|) + ∫ y, |ρ y| := by
          have hA : Integrable fun y : Space 3 =>
              S * 8 * (‖y - x‖⁻¹ * ((1 + ‖y - x‖) ^ 3)⁻¹) + |f y| := (hk.const_mul _).add hf.abs
          rw [integral_add hA hρ, integral_add (hk.const_mul _) hf.abs, integral_const_mul,
            integral_sub_right_eq_self (μ := (volume : Measure (Space 3)))
              (fun z : Space 3 => ‖z‖⁻¹ * ((1 + ‖z‖) ^ 3)⁻¹) x]
        exact mul_le_mul_of_nonneg_left (h1.trans h2.le) (abs_nonneg G)

end PhyslibAlpha.NewtonianPotential
