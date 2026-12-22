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
# Observables of a POVM

A POVM turns every bounded function of the measured outcome into an observable.

## i. Overview

Let `E` be a POVM with outcomes in `X`. A bounded function `f` on `X` has the observable `∫ f dE`.
The observable of the indicator of an event is the effect of the event. The observable of the
constant function `1` is the unit and positive functions have positive observables. So sending
`f` to its observable is a channel from the classical system on `X`. The observables are assumed
to be complete.

## ii. Key results

- `ProbabilisticTheory.POVM.observable` : the observable of a function of the outcome.
- `ProbabilisticTheory.POVM.observable_indicator` : the observable of the indicator of an event
  is the effect of the event.
- `ProbabilisticTheory.POVM.toChannel` : the channel of a POVM.

## iii. Table of contents

- A. The observable of a function of the outcome
- B. The channel of a POVM

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory.Classical MeasureTheory SimpleFunc

namespace ProbabilisticTheory.POVM

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (E : P.POVM X)

/-! ## A. The observable of a function of the outcome -/

/-- The observable of a function with finitely many values is at most as large as the
function. -/
lemma norm_integralOfAdditive_effect_le (f : SimpleFunc X ℝ) :
    ‖integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union f‖ ≤ ‖ofSimpleFunc f‖ := by
  have h := integralOfAdditive_mem_Icc (Subtype.val ∘ E.effect) E.effect_union
    (fun s ↦ (E.effect s).2.1) ((norm_le_iff (f := ofSimpleFunc f) (norm_nonneg _)).mp le_rfl)
  rw [Function.comp_apply, show E.effect ⟨Set.univ, .univ⟩ = 1 from E.effect_top] at h
  exact orderUnitNorm_le ⟨norm_nonneg _, h.1, h.2⟩

variable [CompleteSpace P.Observables]

/-- The observable `∫ f dE` that a POVM `E` assigns to a bounded function `f` on the outcomes. -/
noncomputable def observable : Observables (measurable X) →L[ℝ] P.Observables :=
  (integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union).extendOfNorm ofSimpleFunc

/-- The observable of a function `f` with finitely many values `r` is the sum of
`r • E.effect (f⁻¹' {r})`. -/
lemma observable_ofSimpleFunc (f : SimpleFunc X ℝ) : E.observable (ofSimpleFunc f) =
    integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union f :=
  LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc
    ⟨1, fun f ↦ (E.norm_integralOfAdditive_effect_le f).trans_eq (one_mul _).symm⟩ f

/-- The observable of the indicator of an event is the effect of the event. -/
@[simp]
lemma observable_indicator (s : Event X) : E.observable (indicator s) = E.effect s := by
  rw [← ofSimpleFunc_piecewise_one_zero, observable_ofSimpleFunc, integralOfAdditive_piecewise]
  rfl

/-- The observable of the constant function `1` is the unit. -/
@[simp]
lemma observable_one : E.observable 1 = 1 := by
  rw [← ofSimpleFunc_const_one, observable_ofSimpleFunc, integralOfAdditive_const, one_smul]
  exact congrArg Subtype.val E.effect_top

/-- A positive function on the outcomes has a positive observable. -/
lemma observable_nonneg {f : Observables (measurable X)} (hf : 0 ≤ f) : 0 ≤ E.observable f := by
  refine ge_of_tendsto' ((E.observable.continuous.tendsto f).comp (tendsto_approxObservables f)) ?_
  intro n
  rw [Function.comp_apply, approxObservables, observable_ofSimpleFunc]
  exact integralOfAdditive_nonneg _ _ (fun s ↦ (E.effect s).2.1) fun x ↦
    SimpleFunc.dyadicApprox_nonneg n (le_def.mp hf x)

/-! ## B. The channel of a POVM -/

/-- The channel of a POVM `E` sends a function `f` on the outcomes to the observable `∫ f dE`. -/
noncomputable def toChannel : Channel (measurable X) P :=
  .ofLinearMap E.observable.toLinearMap (fun _ ↦ E.observable_nonneg) E.observable_one

lemma toChannel_apply (f : Observables (measurable X)) : E.toChannel f = E.observable f := rfl

/-- The channel of a POVM sends the indicator of an event to the effect of the event. -/
@[simp]
lemma toChannel_indicator (s : Event X) : E.toChannel (indicator s) = E.effect s :=
  E.observable_indicator s

end ProbabilisticTheory.POVM
