/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Continuity of averages under translations

The average of a bounded function against a translated density depends continuously on the
translation.

## i. Overview

A bounded function `f` is averaged against a density `h`. Moving the argument of `f` by a vector
`v` changes the average to `∫ f (v +ᵥ x) * h x`. It depends continuously on `v` even if `f` is
discontinuous, because translations act continuously on integrable functions.

## ii. Key results

- `MeasureTheory.continuous_integral_vadd_mul` : averages against a density are continuous under
  translations.

## iii. Table of contents

- A. Translated averages

## iv. References

* None.

-/

@[expose] public section

open scoped ENNReal
open DomAddAct

namespace MeasureTheory

/-! ## A. Translated averages -/

variable {V X : Type*} [AddGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [OpensMeasurableSpace V] [TopologicalSpace X] [R1Space X]
  [MeasurableSpace X] [BorelSpace X] [AddAction V X] [ContinuousVAdd V X] {ν : Measure X}
  [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [VAddInvariantMeasure V X ν]

/-- The average of a bounded function against an integrable density changes continuously when the
argument of the function is translated. -/
lemma continuous_integral_vadd_mul {f h : X → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (hh : Integrable h ν) : Continuous fun v : V ↦ ∫ x, f (v +ᵥ x) * h x ∂ν := by
  obtain ⟨C, hC⟩ := hb
  have hf' : MemLp f ∞ ν := memLp_top_of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hh' : MemLp h 1 ν := memLp_one_iff_integrable.mpr hh
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hc : Continuous fun v : V ↦ mk (-v) +ᵥ hh'.toLp h :=
    (continuous_mk.comp continuous_neg).vadd continuous_const
  refine ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν ∞ 1 (hf'.toLp f)).continuous.comp hc |>.congr ?_
  intro v
  rw [Function.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ← integral_vadd_eq_self (fun x ↦ f (v +ᵥ x) * h x) (g := -v)]
  refine integral_congr_ae ?_
  filter_upwards [hf'.coeFn_toLp, (mk_vadd_toLp (-v) hh' ▸ MemLp.coeFn_toLp _ :
    ⇑(mk (-v) +ᵥ hh'.toLp h) =ᵐ[ν] _)] with x hx hx'
  rw [hx, hx', ContinuousLinearMap.mul_apply', vadd_neg_vadd]

end MeasureTheory
