/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Physlib.Mathematics.ForMathlib.AdditiveSetFunction
public import Physlib.ProbabilisticTheory.Classical.ApproxObservables

/-!
# Channels of classical systems

A normal channel from a classical system is determined by the indicators of events. A channel
from a classical system can be given on the observables with finitely many values.

## i. Overview

Every observable is the supremum of an increasing sequence of finite combinations of
indicators. A normal channel preserves this supremum, so it is determined by the indicators.

Every observable is also a limit in norm of observables with finitely many values. A positive
linear map on these that sends `1` to `1` does not increase the norm. If the observables of the
target system are complete, it therefore extends to a channel on all observables.

In particular an assignment of positive observables to events gives a channel, if it adds over
disjoint events and gives `1` on the certain event. The channel sends the indicator of an event
to the observable of the event.

## ii. Key results

- `ProbabilisticTheory.Classical.ext_of_isNormal` : normal channels that agree on the indicators of
  events are equal.
- `ProbabilisticTheory.Classical.channelOfSimpleFunc` : the channel extending a positive linear
  map on the functions with finitely many values that sends `1` to `1`.
- `ProbabilisticTheory.Classical.channelOfAdditive` : the channel of an additive assignment of
  positive observables to events.

## iii. Table of contents

- A. Normal channels are determined by events
- B. Channels from observables with finitely many values
- C. Channels from observables of events

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

variable {X : Type*} [MeasurableSpace X] {Q : ProbabilisticTheory}

/-! ## A. Normal channels are determined by events -/

/-- Normal channels that agree on the indicators of all events are equal. -/
lemma ext_of_isNormal {φ ψ : Channel (measurable X) Q} (hφ : φ.IsNormal) (hψ : ψ.IsNormal)
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s)) : φ = ψ := by
  ext f
  refine (hφ _ _ (monotone_approxObservables f) (isLUB_approxObservables f)).unique ?_
  simpa only [Function.comp_def, approxObservables, apply_ofSimpleFunc_eq h] using
    hψ _ _ (monotone_approxObservables f) (isLUB_approxObservables f)

/-! ## B. Channels from observables with finitely many values -/

section channelOfSimpleFunc

open MeasureTheory

variable {P : ProbabilisticTheory} (T : SimpleFunc X ℝ →ₗ[ℝ] P.Observables)
  (hT : ∀ f, 0 ≤ f → 0 ≤ T f) (hT₁ : T (.const X 1) = 1)

include hT hT₁ in
/-- A positive linear map `T` on the functions with finitely many values with `T 1 = 1` does not
increase the norm. -/
lemma norm_apply_le_norm_ofSimpleFunc (f : SimpleFunc X ℝ) : ‖T f‖ ≤ ‖ofSimpleFunc f‖ := by
  have hf := (norm_le_iff (f := ofSimpleFunc f) (norm_nonneg _)).mp le_rfl
  have hc : T (.const X ‖ofSimpleFunc f‖) = ‖ofSimpleFunc f‖ • 1 := by
    rw [← hT₁, ← map_smul]
    exact congrArg T (SimpleFunc.ext (by simp))
  have h₁ := hT (.const X ‖ofSimpleFunc f‖ + f)
    fun x ↦ neg_le_iff_add_nonneg'.mp (abs_le.mp (hf x)).1
  have h₂ := hT (.const X ‖ofSimpleFunc f‖ - f) fun x ↦ sub_nonneg.mpr (abs_le.mp (hf x)).2
  rw [map_add, hc] at h₁
  rw [map_sub, hc] at h₂
  exact orderUnitNorm_le ⟨norm_nonneg _, neg_le_iff_add_nonneg'.mpr h₁, sub_nonneg.mp h₂⟩

variable [CompleteSpace P.Observables]

include hT hT₁ in
/-- The continuous extension of `T` to all observables agrees with `T` on the observables with
finitely many values. -/
lemma extendOfNorm_ofSimpleFunc_apply (f : SimpleFunc X ℝ) :
    T.extendOfNorm ofSimpleFunc (ofSimpleFunc f) = T f :=
  LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc
    ⟨1, fun f ↦ (norm_apply_le_norm_ofSimpleFunc T hT hT₁ f).trans_eq (one_mul _).symm⟩ f

include hT hT₁ in
/-- The continuous extension of `T` to all observables is positive. -/
lemma extendOfNorm_ofSimpleFunc_nonneg {f : Observables (measurable X)} (hf : 0 ≤ f) :
    0 ≤ T.extendOfNorm ofSimpleFunc f := by
  refine isClosed_Ici_zero.mem_of_tendsto (((T.extendOfNorm ofSimpleFunc).continuous.tendsto
    f).comp (tendsto_approxObservables f)) (.of_forall ?_)
  intro n
  rw [Function.comp_apply, approxObservables, extendOfNorm_ofSimpleFunc_apply T hT hT₁]
  exact hT _ fun x ↦ SimpleFunc.dyadicApprox_nonneg n (le_def.mp hf x)

include hT hT₁ in
/-- The continuous extension of `T` to all observables sends `1` to `1`. -/
lemma extendOfNorm_ofSimpleFunc_one : T.extendOfNorm ofSimpleFunc 1 = 1 := by
  rw [← ofSimpleFunc_const_one, extendOfNorm_ofSimpleFunc_apply T hT hT₁, hT₁]

/-- A positive linear map `T` on the functions with finitely many values with `T 1 = 1` extends to
a channel. The channel sends an observable `f` with finitely many values to `T f`. -/
noncomputable def channelOfSimpleFunc : Channel (measurable X) P :=
  .ofLinearMap (T.extendOfNorm ofSimpleFunc).toLinearMap
    (fun _ ↦ extendOfNorm_ofSimpleFunc_nonneg T hT hT₁) (extendOfNorm_ofSimpleFunc_one T hT hT₁)

@[simp]
lemma channelOfSimpleFunc_ofSimpleFunc (f : SimpleFunc X ℝ) :
    channelOfSimpleFunc T hT hT₁ (ofSimpleFunc f) = T f :=
  extendOfNorm_ofSimpleFunc_apply T hT hT₁ f

end channelOfSimpleFunc

/-! ## C. Channels from observables of events -/

section channelOfAdditive

open MeasureTheory SimpleFunc

variable {P : ProbabilisticTheory} [CompleteSpace P.Observables] (m : Event X → P.Observables)
  (hm : ∀ {s t : Event X}, Disjoint (s : Set X) t → m (s ∪ t) = m s + m t) (hm₀ : ∀ s, 0 ≤ m s)
  (hm₁ : m ⊤ = 1)

/-- An assignment `m` of positive observables to events that adds over disjoint events and gives
`1` on the certain event extends to a channel. The channel sends an observable `f` with finitely
many values `r` to the sum of `r • m (f⁻¹' {r})`. -/
noncomputable def channelOfAdditive : Channel (measurable X) P :=
  channelOfSimpleFunc (integralOfAdditive m hm) (fun _ ↦ integralOfAdditive_nonneg m hm hm₀)
    ((integralOfAdditive_const m hm 1).trans ((one_smul _ _).trans hm₁))

/-- The channel of `m` sends the indicator of an event `s` to `m s`. -/
@[simp]
lemma channelOfAdditive_indicator (s : Event X) :
    channelOfAdditive m hm hm₀ hm₁ (indicator s) = m s := by
  rw [← ofSimpleFunc_piecewise_one_zero, channelOfAdditive, channelOfSimpleFunc_ofSimpleFunc,
    integralOfAdditive_piecewise]

end channelOfAdditive

end ProbabilisticTheory.Classical
