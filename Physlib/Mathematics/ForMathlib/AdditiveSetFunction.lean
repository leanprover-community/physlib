/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Integral.FinMeasAdditive

/-!
# Integrals of simple functions against additive set functions

The integral of a simple function against an additive set function.

## i. Overview

An additive set function `m` assigns a vector `m s` to every measurable set `s` such that
`m (s ∪ t) = m s + m t` for disjoint sets `s` and `t`. A simple function `f` takes only finitely
many values. Its integral against `m` is the sum of `r • m (f⁻¹' {r})` over the values `r` of `f`.

This integral is linear in `f`. The integral of the indicator function of a set `s` is `m s`. If
every `m s` is nonnegative, then the integral of a nonnegative simple function is nonnegative
and the integral of a simple function with values in `[-c, c]` lies between `-(c • m ⊤)` and
`c • m ⊤`.

## ii. Key results

- `MeasureTheory.SimpleFunc.integralOfAdditive` : the integral of simple functions against an
  additive set function.

## iii. Table of contents

- A. The integral of simple functions

## iv. References

* None.

-/

@[expose] public section

namespace MeasureTheory.SimpleFunc

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (m : Subtype (MeasurableSet : Set α → Prop) → E)

/-! ## A. The integral of simple functions -/

open scoped Classical in
/-- The continuous linear map `r ↦ r • m s` for a measurable set `s` and zero for other sets. -/
noncomputable def smulOfAdditive (s : Set α) : ℝ →L[ℝ] E :=
  .toSpanSingleton ℝ (if h : MeasurableSet s then m ⟨s, h⟩ else 0)

lemma smulOfAdditive_apply {s : Set α} (hs : MeasurableSet s) (r : ℝ) :
    smulOfAdditive m s r = r • m ⟨s, hs⟩ := by
  simp [smulOfAdditive, hs]

variable (hm : ∀ {s t : Subtype (MeasurableSet : Set α → Prop)}, Disjoint (s : Set α) t →
  m (s ∪ t) = m s + m t)

include hm in
/-- The maps `smulOfAdditive m s` are additive over disjoint measurable sets. -/
lemma finMeasAdditive_smulOfAdditive : FinMeasAdditive (0 : Measure α) (smulOfAdditive m) := by
  intro s t hs ht _ _ h
  simp only [smulOfAdditive, hs, ht, hs.union ht, dite_true]
  rw [← ContinuousLinearMap.toSpanSingleton_add]
  exact congrArg _ (hm (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) h)

/-- The integral of a simple function `f` against an additive set function `m`, the sum of
`r • m (f⁻¹' {r})` over the values `r` of `f`. -/
noncomputable def integralOfAdditive : SimpleFunc α ℝ →ₗ[ℝ] E where
  toFun := setToSimpleFunc (smulOfAdditive m)
  map_add' _ _ := setToSimpleFunc_add _ (finMeasAdditive_smulOfAdditive m hm)
    integrable_zero_measure integrable_zero_measure
  map_smul' r _ := setToSimpleFunc_smul_real _ (finMeasAdditive_smulOfAdditive m hm) r
    integrable_zero_measure

/-- The integral of `f` is the sum of `r • m (f⁻¹' {r})` over the values `r` of `f`. -/
lemma integralOfAdditive_apply (f : SimpleFunc α ℝ) : integralOfAdditive m hm f =
    ∑ r ∈ f.range, r • m ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ :=
  Finset.sum_congr rfl fun r _ ↦ smulOfAdditive_apply m (f.measurableSet_fiber r) r

/-- The integral of the indicator of a measurable set `s` is `m s`. -/
lemma integralOfAdditive_piecewise {s : Set α} (hs : MeasurableSet s) :
    integralOfAdditive m hm (piecewise s hs 1 0) = m ⟨s, hs⟩ := by
  refine (setToSimpleFunc_indicator _ (finMeasAdditive_smulOfAdditive m hm).map_empty_eq_zero hs
    1).trans ?_
  rw [smulOfAdditive_apply m hs, one_smul]

/-- The integral of the constant `c` is `c • m ⊤`. -/
lemma integralOfAdditive_const (c : ℝ) : integralOfAdditive m hm (const α c) = c • m ⊤ :=
  (setToSimpleFunc_const _ (finMeasAdditive_smulOfAdditive m hm).map_empty_eq_zero c).trans
    (smulOfAdditive_apply m .univ c)

/-- The integral of a nonnegative simple function against a nonnegative set function is
nonnegative. -/
lemma integralOfAdditive_nonneg [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (hm₀ : ∀ s, 0 ≤ m s) {f : SimpleFunc α ℝ} (hf : 0 ≤ f) : 0 ≤ integralOfAdditive m hm f := by
  refine setToSimpleFunc_nonneg _ ?_ f hf
  intro s r hr
  by_cases hs : MeasurableSet s
  · rw [smulOfAdditive_apply m hs]
    exact smul_nonneg hr (hm₀ _)
  · simp [smulOfAdditive, hs]

/-- The integral of a simple function with values in `[-c, c]` against a nonnegative set function
`m` lies between `-(c • m ⊤)` and `c • m ⊤`. -/
lemma integralOfAdditive_mem_Icc [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (hm₀ : ∀ s, 0 ≤ m s) {f : SimpleFunc α ℝ} {c : ℝ} (hf : ∀ x, |f x| ≤ c) :
    integralOfAdditive m hm f ∈ Set.Icc (-(c • m ⊤)) (c • m ⊤) := by
  have h₁ := integralOfAdditive_nonneg m hm hm₀ (f := const α c + f)
    (fun x ↦ neg_le_iff_add_nonneg'.mp (abs_le.mp (hf x)).1)
  have h₂ := integralOfAdditive_nonneg m hm hm₀ (f := const α c - f)
    (fun x ↦ sub_nonneg.mpr (abs_le.mp (hf x)).2)
  rw [_root_.map_add, integralOfAdditive_const] at h₁
  rw [_root_.map_sub, integralOfAdditive_const] at h₂
  exact ⟨neg_le_iff_add_nonneg'.mpr h₁, sub_nonneg.mp h₂⟩

end MeasureTheory.SimpleFunc
