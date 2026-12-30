/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Effect
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Classical observables with finitely many values

An observable with finitely many values is a finite linear combination of indicators of events.

## i. Overview

A measurable function with finitely many values is an observable of the classical system. It is the
sum of its values, each multiplied by the indicator of the event on which the value is taken. The
expectation values of all such observables are therefore fixed by the probabilities of events. The
same holds for every channel from the classical system.

## ii. Key results

- `ProbabilisticTheory.Classical.observablesOfSimpleFunc` : a function with finitely many values
  as an observable.
- `ProbabilisticTheory.Classical.observablesOfSimpleFunc_eq_sum_indicator` : an observable with
  finitely many values is a finite linear combination of indicators.

## iii. Table of contents

- A. Observables with finitely many values
- B. Linear combinations of indicators

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory

namespace ProbabilisticTheory.Classical

variable {X : Type*} [MeasurableSpace X]

/-! ## A. Observables with finitely many values -/

/-- A function with finitely many values as an observable. -/
noncomputable def observablesOfSimpleFunc : SimpleFunc X ℝ →ₗ[ℝ] Observables (measurable X) where
  toFun g := ofFun g g.measurable (g.map abs).exists_forall_le
  map_add' _ _ := DFunLike.ext _ _ (by intro x; rw [add_apply]; rfl)
  map_smul' _ _ := DFunLike.ext _ _ (by intro x; rw [smul_apply]; rfl)

@[simp]
lemma coe_observablesOfSimpleFunc (g : SimpleFunc X ℝ) : ⇑(observablesOfSimpleFunc g) = g := rfl

/-- The constant function `1` is the unit observable. -/
lemma observablesOfSimpleFunc_const_one : observablesOfSimpleFunc (.const X 1) = 1 :=
  DFunLike.ext _ _ (by simp)

/-! ## B. Linear combinations of indicators -/

/-- The function that is `1` on an event and `0` elsewhere is the indicator of the event. -/
@[simp]
lemma observablesOfSimpleFunc_piecewise_eq_indicator (s : Event X) :
    observablesOfSimpleFunc (.piecewise s s.2 1 0) = (indicator s : Observables (measurable X)) :=
  DFunLike.ext _ _ (by simp [Set.indicator, Set.piecewise])

/-- An observable with finitely many values is a finite linear combination of event indicators. -/
lemma observablesOfSimpleFunc_eq_sum_indicator (g : SimpleFunc X ℝ) :
    observablesOfSimpleFunc g = ∑ y ∈ g.range,
      y • (indicator ⟨g ⁻¹' {y}, g.measurableSet_preimage _⟩ : Observables (measurable X)) := by
  apply DFunLike.ext
  intro x
  simp only [sum_apply, smul_apply, coe_indicator, coe_observablesOfSimpleFunc]
  symm
  rw [Finset.sum_eq_single_of_mem (g x) (g.mem_range_self x)]
  · simp
  · intro y _ hy
    rw [Set.indicator_of_notMem (show x ∉ g ⁻¹' {y} from hy.symm), smul_zero]

/-- Channels that agree on the indicators of events agree on observables with finitely many
values, which are finite combinations of indicators. -/
lemma apply_observablesOfSimpleFunc_eq_of_indicator {Q : ProbabilisticTheory}
    {φ ψ : Channel (measurable X) Q} (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s))
    (g : SimpleFunc X ℝ) : φ (observablesOfSimpleFunc g) = ψ (observablesOfSimpleFunc g) := by
  simp [observablesOfSimpleFunc_eq_sum_indicator, h]

end ProbabilisticTheory.Classical
