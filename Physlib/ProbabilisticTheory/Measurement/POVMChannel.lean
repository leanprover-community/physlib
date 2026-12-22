/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Physlib.Mathematics.ForMathlib.AdditiveSetFunction
public import Physlib.ProbabilisticTheory.Measurement.POVM
public import Physlib.ProbabilisticTheory.Classical.Channel

/-!
# The channel of a POVM

A POVM gives a channel from the classical system on its outcomes.

## i. Overview

Let `E` be a POVM with outcomes in `X`. Its channel sends a bounded function `f` on `X` to the
observable `∫ f dE`. The channel sends the indicator of an event to the effect of the event.

## ii. Key results

- `ProbabilisticTheory.POVM.toChannel` : the channel of a POVM.
- `ProbabilisticTheory.POVM.toChannel_indicator` : the channel of a POVM sends the indicator of an
  event to the effect of the event.

## iii. Table of contents

- A. The channel as a continuous linear map
- B. The channel of a POVM

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory.Classical MeasureTheory SimpleFunc

namespace ProbabilisticTheory.POVM

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (E : P.POVM X)

/-! ## A. The channel as a continuous linear map -/

variable [CompleteSpace P.Observables]

/-- The channel of a POVM `E` as a continuous linear map. It sends a bounded function `f` on the
outcomes to the observable `∫ f dE`. -/
noncomputable def toContinuousLinearMap : Observables (measurable X) →L[ℝ] P.Observables :=
  (integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union).extendOfNorm ofSimpleFunc

/-- A function `f` with finitely many values `r` is sent to the sum of
`r • E.effect (f⁻¹' {r})`. -/
lemma toContinuousLinearMap_ofSimpleFunc (f : SimpleFunc X ℝ) :
    E.toContinuousLinearMap (ofSimpleFunc f) =
      integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union f := by
  refine LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc ⟨1, ?_⟩ f
  intro g
  have h := integralOfAdditive_mem_Icc (Subtype.val ∘ E.effect) E.effect_union
    (fun s ↦ (E.effect s).2.1) ((norm_le_iff (f := ofSimpleFunc g) (norm_nonneg _)).mp le_rfl)
  rw [Function.comp_apply, E.effect_top] at h
  rw [one_mul]
  exact orderUnitNorm_le ⟨norm_nonneg _, h.1, h.2⟩

/-- The constant function `1` is sent to the unit. -/
lemma toContinuousLinearMap_one : E.toContinuousLinearMap 1 = 1 := by
  rw [← ofSimpleFunc_const_one, toContinuousLinearMap_ofSimpleFunc, integralOfAdditive_const,
    one_smul]
  exact congrArg Subtype.val E.effect_top

/-- A positive function is sent to a positive observable. -/
lemma toContinuousLinearMap_nonneg {f : Observables (measurable X)} (hf : 0 ≤ f) :
    0 ≤ E.toContinuousLinearMap f := by
  refine ge_of_tendsto' ((E.toContinuousLinearMap.continuous.tendsto f).comp
    (tendsto_approxObservables f)) ?_
  intro n
  rw [Function.comp_apply, approxObservables, toContinuousLinearMap_ofSimpleFunc]
  exact integralOfAdditive_nonneg _ _ (fun s ↦ (E.effect s).2.1) fun x ↦
    SimpleFunc.dyadicApprox_nonneg n (le_def.mp hf x)

/-! ## B. The channel of a POVM -/

/-- The channel of a POVM `E` sends a function `f` on the outcomes to the observable `∫ f dE`. -/
noncomputable def toChannel : Channel (measurable X) P :=
  .ofLinearMap E.toContinuousLinearMap.toLinearMap (fun _ ↦ E.toContinuousLinearMap_nonneg)
    E.toContinuousLinearMap_one

/-- The channel of a POVM sends the indicator of an event to the effect of the event. -/
@[simp]
lemma toChannel_indicator (s : Event X) : E.toChannel (indicator s) = E.effect s := by
  rw [← ofSimpleFunc_piecewise_one_zero]
  exact (E.toContinuousLinearMap_ofSimpleFunc _).trans (integralOfAdditive_piecewise _ _ s.2)

end ProbabilisticTheory.POVM
