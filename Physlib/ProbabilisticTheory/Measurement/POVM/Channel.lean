/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.AdditiveSetFunction
public import Physlib.ProbabilisticTheory.Measurement.POVM.Basic
public import Physlib.ProbabilisticTheory.Classical.Channel

/-!
# The channel of a POVM

A POVM turns functions of the measurement outcome into observables.

## i. Overview

A POVM `E` gives the probability of every outcome of a measurement. A function `f` of the outcome
has the observable `∫ f dE`. Its expectation value is the average of `f` over the outcomes.

The map `f ↦ ∫ f dE` is the channel of the POVM. It sends an event to its effect.

The integral is constructed like the Lebesgue integral. It is a finite sum for functions with
finitely many values and a limit of such sums for all others.

## ii. Key results

- `ProbabilisticTheory.POVM.toChannel` : the channel of a POVM.
- `ProbabilisticTheory.POVM.toChannel_indicator` : the channel of a POVM sends the indicator of an
  event to the effect of the event.

## iii. Table of contents

- A. Construction of the integral
- B. The channel of a POVM

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory.Classical MeasureTheory SimpleFunc

namespace ProbabilisticTheory.POVM

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (E : P.POVM X)

/-! ## A. Construction of the integral -/

/-- The integral `∫ f dE` for functions `f` with finitely many values, the first step in the
construction of the channel of a POVM `E`. -/
noncomputable def discreteIntegral : SimpleFunc X ℝ →ₗ[ℝ] P.Observables :=
  integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union

/-- The integral is the sum of the values of `f` times the effects of the events on which `f` takes
them. -/
lemma discreteIntegral_apply (f : SimpleFunc X ℝ) : E.discreteIntegral f =
    ∑ r ∈ f.range, r • (E.effect ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ : P.Observables) :=
  integralOfAdditive_apply _ E.effect_union f

/-- The integral of the constant function `1` is the certain outcome. -/
lemma discreteIntegral_one : E.discreteIntegral 1 = 1 :=
  (integralOfAdditive_const _ E.effect_union 1).trans (by simp [E.effect_top])

/-- The integral of the indicator of an event is the effect of the event. -/
lemma discreteIntegral_piecewise (s : Event X) :
    E.discreteIntegral (piecewise s s.2 1 0) = E.effect s :=
  integralOfAdditive_piecewise _ E.effect_union s.2

/-- The integral of `f` is at most as large as `f`. -/
lemma norm_discreteIntegral_le (f : SimpleFunc X ℝ) :
    ‖E.discreteIntegral f‖ ≤ ‖observablesOfSimpleFunc f‖ := by
  have h := integralOfAdditive_mem_Icc _ E.effect_union (fun s ↦ (E.effect s).2.1)
    ((norm_le_iff (f := observablesOfSimpleFunc f) (norm_nonneg _)).mp le_rfl)
  rw [E.effect_top] at h
  exact orderUnitNorm_le ⟨norm_nonneg _, h⟩

/-! ## B. The channel of a POVM -/

/-- The channel of a POVM `E` sends a function `f` of the outcome to the observable `∫ f dE`. -/
noncomputable def toChannel [CompleteSpace P.Observables] : Channel (measurable X) P :=
  .ofDense (e := observablesOfSimpleFunc.toLinearMap) denseRange_observablesOfSimpleFunc
    E.norm_discreteIntegral_le (map_one observablesOfSimpleFunc) E.discreteIntegral_one

/-- For functions with finitely many values the channel of a POVM is the finite sum. -/
lemma toChannel_observablesOfSimpleFunc [CompleteSpace P.Observables] (f : SimpleFunc X ℝ) :
    E.toChannel (observablesOfSimpleFunc f) = E.discreteIntegral f :=
  Channel.ofDense_apply (e := observablesOfSimpleFunc.toLinearMap) _ _ _ _ f

/-- The channel of a POVM sends the indicator of an event to the effect of the event. -/
@[simp]
lemma toChannel_indicator [CompleteSpace P.Observables] (s : Event X) :
    E.toChannel (indicator s) = E.effect s := by
  rw [← observablesOfSimpleFunc_piecewise_eq_indicator, toChannel_observablesOfSimpleFunc,
    discreteIntegral_piecewise]

end ProbabilisticTheory.POVM
