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
# Dyadic approximations

A bounded measurable real function is approximated by rounding its values down to multiples of
`2⁻ⁿ`. Every simple function is a finite combination of indicators of its level sets.

## i. Overview

The dyadic approximations increase with `n` and lie within `2⁻ⁿ` of the function.

## ii. Key results

- `MeasureTheory.SimpleFunc.dyadicApprox` : the function rounded down to multiples of `2⁻ⁿ`.
- `MeasureTheory.SimpleFunc.monotone_dyadicApprox` : the approximations increase.
- `MeasureTheory.SimpleFunc.sum_range_mul_indicator` : a simple function is a finite
  combination of indicators of its level sets.

## iii. Table of contents

- A. Dyadic approximations
- B. Level sets

## iv. References

-/

@[expose] public section

open Filter Topology

namespace MeasureTheory.SimpleFunc

variable {α : Type*} [MeasurableSpace α]

/-! ## A. Dyadic approximations -/

/-- A bounded measurable function rounded down to multiples of `2⁻ⁿ`. -/
noncomputable def dyadicApprox (f : α → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (n : ℕ) : SimpleFunc α ℝ :=
  ((2 : ℝ) ^ n)⁻¹ • .map Int.cast
    { toFun x := ⌊2 ^ n * f x⌋
      measurableSet_fiber' k := (hf.const_mul _).floor (measurableSet_singleton k)
      finite_range' := by
        obtain ⟨C, hC⟩ := hb
        refine (Set.finite_Icc ⌊2 ^ n * -C⌋ ⌊2 ^ n * C⌋).subset (Set.range_subset_iff.mpr ?_)
        intro x
        exact ⟨Int.floor_mono (by gcongr; exact (abs_le.mp (hC x)).1),
          Int.floor_mono (by gcongr; exact (abs_le.mp (hC x)).2)⟩ }

variable {f : α → ℝ} {hf : Measurable f} {hb : ∃ C, ∀ x, |f x| ≤ C}

lemma dyadicApprox_apply (n : ℕ) (x : α) :
    dyadicApprox f hf hb n x = (2 ^ n)⁻¹ * ⌊2 ^ n * f x⌋ := rfl

/-- The dyadic approximation misses the function by `2⁻ⁿ` times a fractional part. -/
lemma sub_dyadicApprox (n : ℕ) (x : α) :
    f x - dyadicApprox f hf hb n x = (2 ^ n)⁻¹ * Int.fract (2 ^ n * f x) := by
  rw [dyadicApprox_apply, Int.fract, mul_sub, inv_mul_cancel_left₀ (by positivity)]

/-- The dyadic approximations of a nonnegative value are nonnegative. -/
lemma dyadicApprox_nonneg (n : ℕ) {x : α} (hx : 0 ≤ f x) : 0 ≤ dyadicApprox f hf hb n x := by
  have h : 0 ≤ ⌊2 ^ n * f x⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [dyadicApprox_apply]
  positivity

variable (hf hb) in
/-- The dyadic approximations increase, since `⌊t⌋ + ⌊t⌋ ≤ ⌊t + t⌋`. -/
lemma monotone_dyadicApprox : Monotone (dyadicApprox f hf hb) := by
  refine monotone_nat_of_le_succ ?_
  intro n x
  have h := Int.le_floor_add (2 ^ n * f x) (2 ^ n * f x)
  rw [← two_mul, ← two_mul, ← mul_assoc] at h
  rw [dyadicApprox_apply, dyadicApprox_apply, le_inv_mul_iff₀ (by positivity), pow_succ',
    mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  exact_mod_cast h

/-! ## B. Level sets -/

/-- A simple function is the sum over its values of the value times the indicator of its level
set. -/
lemma sum_range_mul_indicator (f : SimpleFunc α ℝ) (x : α) :
    ∑ y ∈ f.range, y * (f ⁻¹' {y}).indicator 1 x = f x := by
  rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
  · simp
  · intro y _ hy
    rw [Set.indicator_of_notMem (show x ∉ f ⁻¹' {y} from hy.symm), mul_zero]

end MeasureTheory.SimpleFunc
