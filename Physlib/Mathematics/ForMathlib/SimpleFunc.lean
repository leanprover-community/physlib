/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Real simple approximations

A nonnegative measurable real function is the increasing limit of simple functions. Every simple
function is a finite combination of indicators of its level sets. A bounded measurable real
function is the uniform limit of simple functions.

## i. Overview

`realApprox` applies `ENNReal.toReal` to Mathlib's `SimpleFunc.eapprox` of `ENNReal.ofReal ∘ f`.
`dyadicApprox` rounds a bounded function down to multiples of `2⁻ⁿ`.

## ii. Key results

- `MeasureTheory.SimpleFunc.realApprox` : increasing real simple approximations.
- `MeasureTheory.SimpleFunc.tendsto_realApprox` : they converge to the function.
- `MeasureTheory.SimpleFunc.sum_range_mul_indicator` : a simple function is a finite
  combination of indicators of its level sets.
- `MeasureTheory.SimpleFunc.dyadicApprox` : dyadic simple approximations of a bounded function.
- `MeasureTheory.SimpleFunc.abs_dyadicApprox_sub_le` : they are within `2⁻ⁿ` of the function.

## iii. Table of contents

- A. Increasing approximations
- B. Level sets
- C. Uniform approximations

## iv. References

-/

@[expose] public section

open Filter Topology

namespace MeasureTheory.SimpleFunc

variable {α : Type*} [MeasurableSpace α]

/-! ## A. Increasing approximations -/

/-- The increasing real simple approximations of a function, the real parts of `eapprox`. -/
noncomputable def realApprox (f : α → ℝ) (n : ℕ) : SimpleFunc α ℝ :=
  (eapprox (ENNReal.ofReal ∘ f) n).map ENNReal.toReal

lemma monotone_realApprox (f : α → ℝ) : Monotone (realApprox f) := by
  intro m n hmn x
  exact ENNReal.toReal_mono (eapprox_lt_top _ n x).ne (monotone_eapprox _ hmn x)

/-- The real simple approximations of a nonnegative measurable function converge to it. -/
lemma tendsto_realApprox {f : α → ℝ} (hf : Measurable f) {x : α} (h0 : 0 ≤ f x) :
    Tendsto (realApprox f · x) atTop (𝓝 (f x)) := by
  simpa [realApprox, Function.comp_def, ENNReal.toReal_ofReal h0] using
    (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      (tendsto_eapprox hf.ennreal_ofReal x)

/-! ## B. Level sets -/

/-- A simple function is the sum over its values of the value times the indicator of its level
set. -/
lemma sum_range_mul_indicator (f : SimpleFunc α ℝ) (x : α) :
    ∑ y ∈ f.range, y * (f ⁻¹' {y}).indicator 1 x = f x := by
  rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
  · simp
  · intro y _ hy
    rw [Set.indicator_of_notMem (show x ∉ f ⁻¹' {y} from hy.symm), mul_zero]

/-! ## C. Uniform approximations -/

/-- A bounded measurable real function rounded down to multiples of `2⁻ⁿ`. -/
noncomputable def dyadicApprox (f : α → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (n : ℕ) : SimpleFunc α ℝ where
  toFun x := ⌊2 ^ n * f x⌋ / 2 ^ n
  measurableSet_fiber' y := (((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
    (Int.measurable_floor.comp (hf.const_mul _))).div_const _) (MeasurableSet.singleton y)
  finite_range' := by
    obtain ⟨C, hC⟩ := hb
    refine ((Set.finite_Icc (-⌈2 ^ n * C⌉) ⌈2 ^ n * C⌉).image
      ((· / 2 ^ n) ∘ ((↑) : ℤ → ℝ))).subset ?_
    rintro _ ⟨x, rfl⟩
    have h := abs_le.mp (hC x)
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    refine ⟨⌊2 ^ n * f x⌋, ⟨Int.le_floor.mpr ?_, (Int.floor_mono ?_).trans (Int.floor_le_ceil _)⟩,
      rfl⟩
    · push_cast
      nlinarith [Int.le_ceil (2 ^ n * C)]
    · nlinarith

/-- The dyadic approximation is within `2⁻ⁿ` of the function everywhere. -/
lemma abs_dyadicApprox_sub_le (f : α → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (n : ℕ) (x : α) : |dyadicApprox f hf hb n x - f x| ≤ (2 ^ n)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h₁ := Int.floor_le (2 ^ n * f x)
  have h₂ := Int.lt_floor_add_one (2 ^ n * f x)
  change |⌊2 ^ n * f x⌋ / 2 ^ n - f x| ≤ (2 ^ n)⁻¹
  rw [show (⌊2 ^ n * f x⌋ : ℝ) / 2 ^ n - f x = (⌊2 ^ n * f x⌋ - 2 ^ n * f x) / 2 ^ n by
    field_simp, abs_div, abs_of_pos h2, div_le_iff₀ h2, inv_mul_cancel₀ h2.ne']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MeasureTheory.SimpleFunc
