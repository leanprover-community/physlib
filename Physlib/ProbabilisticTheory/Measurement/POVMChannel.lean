/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Physlib.ProbabilisticTheory.Classical.ApproxObservables
public import Mathlib.MeasureTheory.Integral.FinMeasAdditive
public import Physlib.ProbabilisticTheory.Measurement.Distribution
public import Physlib.ProbabilisticTheory.Measurement.POVM

/-!
# The channel of a POVM

Every POVM is the POVM of exactly one measurement.

## i. Overview

A POVM `E` gives the probability of every event. The mean value of a function `f` of the outcome is
then the expectation value of an observable. If `f` has finitely many values `r` this observable is
`∑ r E(f = r)`, where `E(f = r)` is the effect of the outcomes with the value `r`. Every other
function is a limit of functions with finitely many values.

The map from `f` to this observable is the channel of a measurement with the POVM `E`. Measurements
are therefore the same as POVMs and projective measurements are the same as PVMs. Between two
classical systems this is the correspondence `Classical.kernelEquiv` of channels and Markov kernels.

## ii. Key results

- `ProbabilisticTheory.POVM.discreteObservable` : the observable `∑ r E(f = r)`.
- `ProbabilisticTheory.POVM.toChannel` : the channel of a POVM.
- `ProbabilisticTheory.POVM.toMeasurement` : the measurement of a POVM.
- `ProbabilisticTheory.Measurement.povmEquiv` : measurements are the same as POVMs.
- `ProbabilisticTheory.Measurement.pvmEquiv` : projective measurements are the same as PVMs.

## iii. Table of contents

- A. Functions of the outcome with finitely many values
- B. The channel of a POVM
- C. The measurement of a POVM
- D. Measurements are the same as POVMs

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory ProbabilisticTheory.Classical

namespace ProbabilisticTheory

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X]

namespace POVM

variable (E : P.POVM X)

/-! ## A. Functions of the outcome with finitely many values -/

open scoped _root_.Classical in
/-- The map `r ↦ r E(s)` for an event `s`, zero for a set of outcomes that is not an event. -/
noncomputable def smulEffect (s : Set X) : ℝ →L[ℝ] P.Observables :=
  .toSpanSingleton ℝ (if h : MeasurableSet s then (E.effect ⟨s, h⟩ : P.Observables) else 0)

@[simp]
lemma smulEffect_apply (s : Event X) (r : ℝ) :
    E.smulEffect s r = r • (E.effect s : P.Observables) := by
  simp [smulEffect, s.2]

lemma finMeasAdditive_smulEffect : FinMeasAdditive (0 : Measure X) E.smulEffect := by
  intro s t hs ht _ _ h
  lift s to Event X using hs
  lift t to Event X using ht
  ext
  simpa [E.effect_union h] using E.smulEffect_apply (s ∪ t) 1

/-- The observable `∑ r E(f = r)` of a function `f` of the outcome with finitely many values `r`.
Its expectation value is the sum of the values weighted with their probabilities. -/
noncomputable def discreteObservable : SimpleFunc X ℝ →ₗ[ℝ] P.Observables where
  toFun := SimpleFunc.setToSimpleFunc E.smulEffect
  map_add' _ _ := SimpleFunc.setToSimpleFunc_add _ E.finMeasAdditive_smulEffect
    integrable_zero_measure integrable_zero_measure
  map_smul' r _ := SimpleFunc.setToSimpleFunc_smul_real _ E.finMeasAdditive_smulEffect r
    integrable_zero_measure

lemma discreteObservable_apply (f : SimpleFunc X ℝ) : E.discreteObservable f =
    ∑ r ∈ f.range, r • (E.effect ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ : P.Observables) := by
  refine Finset.sum_congr rfl ?_
  intro r _
  exact E.smulEffect_apply ⟨f ⁻¹' {r}, f.measurableSet_fiber r⟩ r

/-- The observable of the indicator of an event is the effect of the event. -/
lemma discreteObservable_indicator (s : Event X) :
    E.discreteObservable (.piecewise s s.2 1 0) = E.effect s :=
  (SimpleFunc.setToSimpleFunc_indicator _ E.finMeasAdditive_smulEffect.map_empty_eq_zero s.2
    1).trans ((E.smulEffect_apply s 1).trans (one_smul ℝ _))

/-- The observable of the constant `1` is the certain outcome. -/
@[simp]
lemma discreteObservable_one : E.discreteObservable 1 = 1 := by
  have h := E.discreteObservable_indicator ⊤
  rw [E.effect_top] at h
  exact (congrArg _ (SimpleFunc.ext (by simp))).trans h

/-- The observable of a positive function is positive. -/
lemma discreteObservable_nonneg {f : SimpleFunc X ℝ} (hf : 0 ≤ f) :
    0 ≤ E.discreteObservable f := by
  refine SimpleFunc.setToSimpleFunc_nonneg _ ?_ f hf
  intro s r hr
  by_cases hs : MeasurableSet s
  · exact (smul_nonneg hr (E.effect ⟨s, hs⟩).2.1).trans_eq (E.smulEffect_apply ⟨s, hs⟩ r).symm
  · simp [smulEffect, hs]

/-- The norm of the observable is at most the largest absolute value of the function. -/
lemma norm_discreteObservable_le (f : SimpleFunc X ℝ) :
    ‖E.discreteObservable f‖ ≤ ‖ofSimpleFunc f‖ := by
  have hf := (norm_le_iff (f := ofSimpleFunc f) (norm_nonneg _)).mp le_rfl
  have h₁ := E.discreteObservable_nonneg (f := ‖ofSimpleFunc f‖ • 1 + f) (by
    intro x
    simpa [neg_le_iff_add_nonneg'] using (abs_le.mp (hf x)).1)
  have h₂ := E.discreteObservable_nonneg (f := ‖ofSimpleFunc f‖ • 1 - f) (by
    intro x
    simpa using (abs_le.mp (hf x)).2)
  rw [map_add, map_smul, discreteObservable_one] at h₁
  rw [map_sub, map_smul, discreteObservable_one] at h₂
  exact orderUnitNorm_le ⟨norm_nonneg _, neg_le_iff_add_nonneg'.mpr h₁, sub_nonneg.mp h₂⟩

/-! ## B. The channel of a POVM -/

variable [CompleteSpace P.Observables]

/-- The channel of a POVM assigns to a function of the outcome the observable whose expectation
value is the mean value of the function. -/
noncomputable def toChannel : Channel (measurable X) P :=
  let T := E.discreteObservable.extendOfNorm ofSimpleFunc
  have h₁ : T 1 = 1 := by
    have h := LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc
      ⟨1, by simpa using E.norm_discreteObservable_le⟩ 1
    rw [discreteObservable_one] at h
    exact (congrArg _ (DFunLike.ext _ _ (by simp))).trans h
  .ofLinearMap T.toLinearMap
    (by
      intro f hf
      refine isClosed_Ici_zero.mem_of_tendsto ((T.continuous.tendsto f).comp
        (tendsto_approxObservables f)) (Filter.Eventually.of_forall ?_)
      intro n
      refine (E.discreteObservable_nonneg ?_).trans_eq
        (LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc
          ⟨1, by simpa using E.norm_discreteObservable_le⟩ _).symm
      intro x
      exact SimpleFunc.dyadicApprox_nonneg n (le_def.mp hf x))
    h₁

/-- The channel of a POVM assigns to a function with finitely many values its discrete
observable. -/
lemma toChannel_ofSimpleFunc (f : SimpleFunc X ℝ) :
    E.toChannel (ofSimpleFunc f) = E.discreteObservable f :=
  LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc
    ⟨1, by simpa using E.norm_discreteObservable_le⟩ f

/-- The channel of a POVM assigns to the indicator of an event the effect of the event. -/
@[simp]
lemma toChannel_indicator (s : Event X) : E.toChannel (indicator s) = E.effect s := by
  have h : (indicator s : Observables (measurable X)) = ofSimpleFunc (.piecewise s s.2 1 0) :=
    DFunLike.ext _ _ (by simp [Set.indicator, Set.piecewise])
  rw [h, toChannel_ofSimpleFunc, discreteObservable_indicator]

/-! ## C. The measurement of a POVM -/

/-- The measurement whose effects are the effects of the POVM. -/
noncomputable def toMeasurement : P.Measurement X where
  toChannel := E.toChannel
  isNormal := isNormal_of_isLUB_indicator (by
    intro s hs
    simpa only [toChannel_indicator, Function.comp_def] using E.isLUB_effect_iUnion hs)

@[simp]
lemma effect_toMeasurement (s : Event X) : E.toMeasurement.effect s = E.effect s :=
  Subtype.ext (E.toChannel_indicator s)

@[simp]
lemma povm_toMeasurement : E.toMeasurement.povm = E := POVM.ext (funext E.effect_toMeasurement)

/-- The expectation value of the observable of a function `f` in a normal state is the mean value of
`f` over the distribution of outcomes. -/
lemma apply_toChannel (ω : P.State) (hω : ω.IsNormal) (f : Observables (measurable X)) :
    ω (E.toChannel f) = ∫ x, f x ∂(E.toMeasurement.distribution ω hω : Measure X) :=
  (E.toMeasurement.integral_distribution ω hω f).symm

end POVM

/-! ## D. Measurements are the same as POVMs -/

variable [CompleteSpace P.Observables]

/-- Measurements with outcomes in `X` are the same as POVMs on `X`. -/
noncomputable def Measurement.povmEquiv : P.Measurement X ≃ P.POVM X where
  toFun := povm
  invFun E := E.toMeasurement
  left_inv M := povm_injective M.povm.povm_toMeasurement
  right_inv E := E.povm_toMeasurement

/-- Projective measurements with outcomes in `X` are the same as PVMs on `X`. -/
noncomputable def Measurement.pvmEquiv : {M : P.Measurement X // M.IsProjective} ≃ P.PVM X where
  toFun M := M.1.pvm M.2
  invFun E := ⟨E.toMeasurement, by simpa [IsProjective] using E.isSharp⟩
  left_inv M := Subtype.ext (povm_injective M.1.povm.povm_toMeasurement)
  right_inv E := PVM.ext (funext E.effect_toMeasurement)

end ProbabilisticTheory
