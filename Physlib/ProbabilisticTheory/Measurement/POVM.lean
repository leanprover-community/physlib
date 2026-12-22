/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.AdditiveSetFunction
public import Physlib.Mathematics.ForMathlib.ExtendOfNorm
public import Physlib.ProbabilisticTheory.Measurement.Basic
public import Physlib.ProbabilisticTheory.Classical.Channel

/-!
# Positive operator-valued measures

The effects of a measurement form a POVM, which determines the measurement.

## i. Overview

A POVM assigns an effect to every event. The certain event has the unit effect. Effects of
disjoint events add up and the effects of increasing events increase to the effect of their union.
A PVM is a POVM with sharp effects, such as the spectral projections of an observable.

A POVM `E` gives every function `f` of the outcome an observable `∫ f dE`. For `f` with finitely
many values `r` it is the sum of `r • E.effect (f⁻¹' {r})`. Every bounded function of the outcome
is a limit of such functions, which gives its observable if the observables are complete. Sending
`f` to `∫ f dE` is a channel. It sends the indicator of an event to the effect of the event.

## ii. Key results

- `ProbabilisticTheory.POVM` : positive operator-valued measures.
- `ProbabilisticTheory.PVM` : projection-valued measures.
- `ProbabilisticTheory.Measurement.povm` : the POVM of a measurement.
- `ProbabilisticTheory.Measurement.povm_injective` : a measurement is determined by its POVM.
- `ProbabilisticTheory.POVM.toChannel` : the channel of a POVM.
- `ProbabilisticTheory.POVM.toChannel_indicator` : the channel of a POVM sends the indicator of an
  event to the effect of the event.

## iii. Table of contents

- A. Positive operator-valued measures
- B. The POVM of a measurement
- C. The channel of a POVM

## iv. References

* None.

-/

@[expose] public section

open Function ProbabilisticTheory.Classical

namespace ProbabilisticTheory

variable (P : ProbabilisticTheory) (X : Type*) [MeasurableSpace X]

/-! ## A. Positive operator-valued measures -/

/-- A positive operator-valued measure assigns an effect to every event. -/
structure POVM where
  /-- The effect of an event. -/
  effect : Event X → P.Effect
  /-- The certain event has the unit effect. -/
  effect_top : effect ⊤ = 1
  /-- Effects of disjoint events add up. -/
  effect_union {s t : Event X} (h : Disjoint (s : Set X) t) :
    (effect (s ∪ t) : P.Observables) = effect s + effect t
  /-- Effects of increasing events increase to the effect of their union. -/
  isLUB_effect_iUnion {s : ℕ → Event X} (hs : Monotone s) :
    IsLUB (Set.range (Subtype.val ∘ effect ∘ s)) (effect (Event.iUnion s))

/-- A projection-valued measure is a POVM with sharp effects. -/
structure PVM extends P.POVM X where
  /-- Every event has a sharp effect. -/
  isSharp (s : Event X) : Effect.IsSharp (effect s)

/-! ## B. The POVM of a measurement -/

namespace Measurement

variable {P X} (M : P.Measurement X)

/-- The POVM of a measurement. -/
noncomputable def povm : P.POVM X where
  effect := M.effect
  effect_top := Subtype.ext (by simp)
  effect_union h := by simp [indicator_union h]
  isLUB_effect_iUnion hs :=
    M.isNormal _ _ ((Subtype.val_monotone _).comp (monotone_indicator.comp hs))
      (isLUB_indicator_iUnion hs)

/-- A measurement is determined by its POVM. -/
lemma povm_injective : Injective (povm : P.Measurement X → P.POVM X) := by
  intro M N h
  apply toChannel_injective
  apply ext_of_isNormal M.isNormal N.isNormal
  intro s
  exact congrArg Subtype.val (congrFun (congrArg POVM.effect h) s)

/-- The PVM of a projective measurement. -/
noncomputable def pvm (hM : M.IsProjective) : P.PVM X := ⟨M.povm, hM⟩

end Measurement

/-! ## C. The channel of a POVM -/

namespace POVM

open MeasureTheory SimpleFunc

variable {P X} (E : P.POVM X)

/-- The observable of a function with finitely many values is at most as large as the
function. -/
lemma norm_integralOfAdditive_effect_le (f : SimpleFunc X ℝ) :
    ‖integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union f‖ ≤ ‖ofSimpleFunc f‖ := by
  have h := integralOfAdditive_mem_Icc (Subtype.val ∘ E.effect) E.effect_union
    (fun s ↦ (E.effect s).2.1) ((norm_le_iff (f := ofSimpleFunc f) (norm_nonneg _)).mp le_rfl)
  rw [Function.comp_apply, show E.effect ⟨Set.univ, .univ⟩ = 1 from E.effect_top] at h
  exact orderUnitNorm_le ⟨norm_nonneg _, h.1, h.2⟩

variable [CompleteSpace P.Observables]

/-- The observable `∫ f dE` of a function `f` of the outcome. -/
noncomputable def observable : Observables (measurable X) →L[ℝ] P.Observables :=
  (integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union).extendOfNorm ofSimpleFunc

/-- The observable of a function `f` with finitely many values `r` is the sum of
`r • E.effect (f⁻¹' {r})`. -/
lemma observable_ofSimpleFunc (f : SimpleFunc X ℝ) : E.observable (ofSimpleFunc f) =
    integralOfAdditive (Subtype.val ∘ E.effect) E.effect_union f :=
  LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc
    ⟨1, fun f ↦ (E.norm_integralOfAdditive_effect_le f).trans_eq (one_mul _).symm⟩ f

/-- A positive function of the outcome has a positive observable. -/
lemma observable_nonneg {f : Observables (measurable X)} (hf : 0 ≤ f) : 0 ≤ E.observable f :=
  LinearMap.extendOfNorm_mem_of_tendsto isClosed_Ici_zero denseRange_ofSimpleFunc
    ⟨1, fun f ↦ (E.norm_integralOfAdditive_effect_le f).trans_eq (one_mul _).symm⟩
    (tendsto_approxObservables f) fun n ↦ integralOfAdditive_nonneg _ _
      (fun s ↦ (E.effect s).2.1) fun x ↦ SimpleFunc.dyadicApprox_nonneg n (le_def.mp hf x)

/-- The constant function `1` has the unit observable. -/
lemma observable_one : E.observable 1 = 1 := by
  rw [← ofSimpleFunc_const_one, observable_ofSimpleFunc, integralOfAdditive_const, one_smul]
  exact congrArg Subtype.val E.effect_top

/-- The channel of a POVM `E` sends a function `f` of the outcome to the observable `∫ f dE`. -/
noncomputable def toChannel : Channel (measurable X) P :=
  .ofLinearMap E.observable.toLinearMap (fun _ ↦ E.observable_nonneg) E.observable_one

lemma toChannel_apply (f : Observables (measurable X)) : E.toChannel f = E.observable f := rfl

/-- The channel of a POVM sends the indicator of an event to the effect of the event. -/
@[simp]
lemma toChannel_indicator (s : Event X) : E.toChannel (indicator s) = E.effect s := by
  rw [toChannel_apply, ← ofSimpleFunc_piecewise_one_zero, observable_ofSimpleFunc,
    integralOfAdditive_piecewise]
  rfl

end POVM

end ProbabilisticTheory
