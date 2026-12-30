/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Physlib.Mathematics.ForMathlib.AdditiveSetFunction
public import Physlib.ProbabilisticTheory.Measurement.POVM.Basic
public import Physlib.ProbabilisticTheory.Classical.Channel

/-!
# The channel of a POVM

A POVM gives a channel from the classical system on its outcomes.

## i. Overview

A POVM `E` with outcomes in `X` is a measure with values in the effects. A bounded measurable
function `f` on `X` has the integral `∫ f dE`, which is an observable. Integration against `E` is
the channel of the POVM. It sends the indicator of an event to the effect of the event.

## ii. Key results

- `ProbabilisticTheory.POVM.integral` : the integral of a function of the outcome against a POVM.
- `ProbabilisticTheory.POVM.toChannel` : the channel of a POVM.
- `ProbabilisticTheory.POVM.toChannel_indicator` : the channel of a POVM sends the indicator of an
  event to the effect of the event.

## iii. Table of contents

- A. The integral against a POVM
- B. The channel of a POVM

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory.Classical MeasureTheory SimpleFunc

namespace ProbabilisticTheory.POVM

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (E : P.POVM X)

/-! ## A. The integral against a POVM -/

/-- The sum of `r • E.effect (f⁻¹' {r})` over the values `r` of a discrete observable `f` has at most
the norm of `f`. -/
lemma norm_sum_effect_le (f : SimpleFunc X ℝ) :
    ‖∑ r ∈ f.range, r • (E.effect ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ : P.Observables)‖ ≤
      ‖observablesOfSimpleFunc f‖ := by
  have h := integralOfAdditive_mem_Icc _ E.effect_union (fun s ↦ (E.effect s).2.1)
    ((norm_le_iff (f := observablesOfSimpleFunc f) (norm_nonneg _)).mp le_rfl)
  rw [E.effect_top, integralOfAdditive_apply] at h
  exact orderUnitNorm_le ⟨norm_nonneg _, h⟩

variable [CompleteSpace P.Observables]

/-- The integral `∫ f dE` of a bounded measurable function `f` on the outcomes against a POVM
`E`. -/
noncomputable def integral : Observables (measurable X) →L[ℝ] P.Observables :=
  (integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union).extendOfNorm
    observablesOfSimpleFunc.toLinearMap

/-- The integral of a function `f` with finitely many values is the sum of
`r • E.effect (f⁻¹' {r})` over the values `r` of `f`. -/
lemma integral_observablesOfSimpleFunc (f : SimpleFunc X ℝ) :
    E.integral (observablesOfSimpleFunc f) =
      ∑ r ∈ f.range, r • (E.effect ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ : P.Observables) := by
  refine (LinearMap.extendOfNorm_eq denseRange_observablesOfSimpleFunc ⟨1, fun g ↦ ?_⟩ f).trans
    (integralOfAdditive_apply _ E.effect_union f)
  simpa [integralOfAdditive_apply] using E.norm_sum_effect_le g

/-- The integral of the constant function `1` is the unit. -/
lemma integral_one : E.integral 1 = 1 := by
  rw [← map_one observablesOfSimpleFunc, integral_observablesOfSimpleFunc]
  refine (integralOfAdditive_apply (Subtype.val ∘ E.effect) E.effect_union _).symm.trans ?_
  exact (integralOfAdditive_const _ E.effect_union 1).trans (by simp [E.effect_top])

/-- The norm of `∫ f dE` is at most the norm of `f`. -/
lemma norm_integral_le (f : Observables (measurable X)) : ‖E.integral f‖ ≤ ‖f‖ := by
  refine (LinearMap.norm_extendOfNorm_apply_le denseRange_observablesOfSimpleFunc 1 (fun g ↦ ?_)
    f).trans_eq (one_mul _)
  simpa [integralOfAdditive_apply] using E.norm_sum_effect_le g

/-! ## B. The channel of a POVM -/

/-- The channel of a POVM `E` sends a function `f` on the outcomes to the observable `∫ f dE`. -/
noncomputable def toChannel : Channel (measurable X) P :=
  .ofContraction E.integral.toLinearMap E.norm_integral_le E.integral_one

lemma toChannel_apply (f : Observables (measurable X)) : E.toChannel f = E.integral f := rfl

/-- The channel of a POVM sends the indicator of an event to the effect of the event. -/
@[simp]
lemma toChannel_indicator (s : Event X) : E.toChannel (indicator s) = E.effect s := by
  rw [toChannel_apply, ← observablesOfSimpleFunc_piecewise_eq_indicator,
    integral_observablesOfSimpleFunc]
  exact (integralOfAdditive_apply (Subtype.val ∘ E.effect) E.effect_union _).symm.trans
    (integralOfAdditive_piecewise _ _ s.2)

end ProbabilisticTheory.POVM
