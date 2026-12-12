/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!

# Smooth cutoff functions

A smooth antitone function steps down from a given value to zero across an interval.

## i. Overview

For `a < b` and `v ≥ 0` there is a smooth antitone function `μ ≥ 0` that equals `v` on
`(-∞, a]` and vanishes on `[b, ∞)`. It is built from Mathlib's `Real.smoothTransition` by
rescaling `[a, b]` to `[0, 1]`. When `v > 0` the function is positive on `(-∞, b)`.

## ii. Key results

- `exists_contDiff_antitone_cutoff` : A smooth antitone cutoff from `v` on `(-∞, a]` to `0` on
  `[b, ∞)`.

## iii. Table of contents

- A. Smooth cutoffs

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.SpecialFunctions.SmoothTransition`.

-/

@[expose] public section

/-!

## A. Smooth cutoffs

-/

noncomputable section

open scoped ContDiff Topology

section

section

open Filter Set MeasureTheory

open scoped ContDiff ENNReal NNReal Topology Nat

/-- A smooth nonincreasing step down from a value `v ≥ 0` to `0`: for `a < b` there is a smooth
antitone function `μ ≥ 0` equal to `v` on `(-∞, a]` and to `0` on `[b, ∞)`. When `v > 0` it is
positive on `(-∞, b)`, so `b` is exactly where it reaches `0`. -/
theorem exists_contDiff_antitone_cutoff {a b v : ℝ} (hab : a < b) (hv : 0 ≤ v) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ Antitone μ ∧ (∀ r, 0 ≤ μ r) ∧ (∀ r, b ≤ r → μ r = 0) ∧
      (∀ r ≤ a, μ r = v) ∧ (0 < v → ∀ r < b, 0 < μ r) := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun r ↦ v * (1 - Real.smoothTransition ((r - a) / (b - a))),
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))),
    fun r s hrs ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hba.le)) _) hv,
    fun r ↦ mul_nonneg hv (sub_nonneg.2 (Real.smoothTransition.le_one _)),
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun hv r hr ↦ ?_⟩
  · have h : 1 ≤ (r - a) / (b - a) := (one_le_div hba).2 (by linarith)
    simp only [Real.smoothTransition.one_of_one_le h, sub_self, mul_zero]
  · have h : (r - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp only [Real.smoothTransition.zero_of_nonpos h, sub_zero, mul_one]
  · have h : (r - a) / (b - a) < 1 := (div_lt_one hba).2 (by linarith)
    exact mul_pos hv (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one h))

end

end

end
