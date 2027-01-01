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

variable [CompleteSpace P.Observables]

/-- The integral `∫ f dE` of a bounded measurable function `f` on the outcomes against a POVM
`E`. -/
protected noncomputable def integral : Observables (measurable X) →L[ℝ] P.Observables :=
  (integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union).extendOfNorm observablesOfSimpleFunc

/-- The integral of a function `f` with finitely many values is the sum of
`r • E.effect (f⁻¹' {r})` over the values `r` of `f`. -/
lemma integral_observablesOfSimpleFunc (f : SimpleFunc X ℝ) :
    E.integral (observablesOfSimpleFunc f) =
      ∑ r ∈ f.range, r • (E.effect ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ : P.Observables) := by
  refine (LinearMap.extendOfNorm_eq denseRange_observablesOfSimpleFunc ⟨1, ?_⟩ f).trans
    (integralOfAdditive_apply _ E.effect_union f)
  intro g
  have h := integralOfAdditive_mem_Icc _ E.effect_union (fun s ↦ (E.effect s).2.1)
    ((norm_le_iff (f := observablesOfSimpleFunc g) (norm_nonneg _)).mp le_rfl)
  rw [E.effect_top] at h
  rw [one_mul]
  exact orderUnitNorm_le ⟨norm_nonneg _, h.1, h.2⟩

/-- The integral of the constant function `1` is the unit. -/
lemma integral_one : E.integral 1 = 1 := by
  rw [← observablesOfSimpleFunc_const_one, integral_observablesOfSimpleFunc]
  refine (integralOfAdditive_apply (Subtype.val ∘ E.effect) E.effect_union _).symm.trans ?_
  rw [integralOfAdditive_const, one_smul, Function.comp_apply, E.effect_top, Effect.coe_one]

/-- The integral of a positive function is positive. -/
lemma integral_nonneg (f : Observables (measurable X)) (hf : 0 ≤ f) : 0 ≤ E.integral f := by
  obtain ⟨g, hg, hgf⟩ := exists_tendsto_observablesOfSimpleFunc_of_nonneg hf
  refine ge_of_tendsto' ((E.integral.continuous.tendsto f).comp hgf) ?_
  intro n
  rw [Function.comp_apply, integral_observablesOfSimpleFunc]
  refine Finset.sum_nonneg ?_
  intro r hr
  obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hr
  exact smul_nonneg (hg n x) (E.effect _).2.1

/-! ## B. The channel of a POVM -/

/-- The channel of a POVM `E` sends a function `f` on the outcomes to the observable `∫ f dE`. -/
noncomputable def toChannel : Channel (measurable X) P :=
  .ofLinearMap E.integral E.integral_nonneg E.integral_one

lemma toChannel_apply (f : Observables (measurable X)) : E.toChannel f = E.integral f := rfl

/-- The channel of a POVM sends the indicator of an event to the effect of the event. -/
@[simp]
lemma toChannel_indicator (s : Event X) : E.toChannel (indicator s) = E.effect s := by
  rw [toChannel_apply, ← observablesOfSimpleFunc_piecewise_eq_indicator,
    integral_observablesOfSimpleFunc]
  exact (integralOfAdditive_apply (Subtype.val ∘ E.effect) E.effect_union _).symm.trans
    (integralOfAdditive_piecewise _ _ s.2)

end ProbabilisticTheory.POVM
