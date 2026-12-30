/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Effect
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Discrete observables

Classical observables that take finitely many values.

## i. Overview

The number of heads in ten coin tosses is a discrete observable. A discrete observable is fixed by
the events on which it takes each of its values. Its expectation value is the sum of the values
weighted by the probabilities of these events.

Every observable is a limit of discrete observables, because its values can be rounded to any
precision. What holds for events therefore extends to all observables.

## ii. Key results

- `ProbabilisticTheory.Classical.observablesOfSimpleFunc` : a function with finitely many values
  as an observable.
- `ProbabilisticTheory.Classical.denseRange_observablesOfSimpleFunc` : every observable is a limit
  of discrete observables.
- `ProbabilisticTheory.Classical.observablesOfSimpleFunc_eq_sum_indicator` : a discrete observable
  is the sum of its values times the indicators of events.

## iii. Table of contents

- A. Discrete observables
- B. Every observable is a limit of discrete observables
- C. Discrete observables and events

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory

namespace ProbabilisticTheory.Classical

variable {X : Type*} [MeasurableSpace X]

/-! ## A. Discrete observables -/

/-- A function with finitely many values as an observable. Sums and products of discrete
observables are again discrete. -/
noncomputable def observablesOfSimpleFunc : SimpleFunc X ℝ →ₐ[ℝ] Observables (measurable X) :=
  .ofLinearMap
    { toFun g := ofFun g g.measurable (g.map abs).exists_forall_le
      map_add' _ _ := by ext; rw [add_apply]; rfl
      map_smul' _ _ := by ext; rw [smul_apply]; rfl }
    (by ext; rw [one_apply]; rfl) (by intros; ext; rw [mul_apply]; rfl)

@[simp]
lemma coe_observablesOfSimpleFunc (g : SimpleFunc X ℝ) : ⇑(observablesOfSimpleFunc g) = g := rfl

/-! ## B. Every observable is a limit of discrete observables -/

/-- Every observable is a limit of discrete observables. Rounding its values down to multiples of
`ε` changes it by at most `ε`. -/
lemma denseRange_observablesOfSimpleFunc : DenseRange (observablesOfSimpleFunc (X := X)) := by
  intro f
  refine Metric.mem_closure_range_iff.mpr fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  obtain ⟨C, hC⟩ := exists_abs_le f
  let k : SimpleFunc X ℤ :=
    { toFun x := ⌊f x / ε⌋
      measurableSet_fiber' n := ((measurable_coe f).div_const ε).floor (measurableSet_singleton n)
      finite_range' := (Set.finite_Icc ⌊-C / ε⌋ ⌊C / ε⌋).subset (Set.range_subset_iff.mpr fun x ↦
        ⟨Int.floor_mono (by gcongr; exact (abs_le.mp (hC x)).1),
          Int.floor_mono (by gcongr; exact (abs_le.mp (hC x)).2)⟩) }
  refine ⟨k.map fun n : ℤ ↦ n * ε, lt_of_le_of_lt ?_ hεδ⟩
  rw [dist_eq_norm, norm_le_iff hε.le]
  intro x
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg (f x) hε)).trans_le
    (Int.sub_floor_div_mul_lt (f x) hε).le

/-! ## C. Discrete observables and events -/

/-- The function that is `1` on an event and `0` elsewhere is the indicator of the event. -/
@[simp]
lemma observablesOfSimpleFunc_piecewise_eq_indicator (s : Event X) :
    observablesOfSimpleFunc (.piecewise s s.2 1 0) =
      (indicator s : Observables (measurable X)) := by
  ext
  simp [Set.indicator, Set.piecewise]

/-- A discrete observable is the sum of its values times the indicators of the events on which it
takes them. -/
lemma observablesOfSimpleFunc_eq_sum_indicator (g : SimpleFunc X ℝ) :
    observablesOfSimpleFunc g = ∑ y ∈ g.range,
      y • (indicator ⟨g ⁻¹' {y}, g.measurableSet_preimage _⟩ : Observables (measurable X)) := by
  ext x
  simp only [sum_apply, smul_apply, coe_indicator, coe_observablesOfSimpleFunc]
  rw [Finset.sum_eq_single_of_mem (g x) (g.mem_range_self x)]
  · simp
  · intro y _ hy
    rw [Set.indicator_of_notMem (show x ∉ g ⁻¹' {y} from hy.symm), smul_zero]

/-- Every classical observable is a limit of linear combinations of events. -/
lemma dense_span_sharp : Dense (Submodule.span ℝ (Set.extremePoints ℝ (Effect (measurable X))) :
    Set (Observables (measurable X))) := by
  refine denseRange_observablesOfSimpleFunc.mono (Set.range_subset_iff.mpr fun g ↦ ?_)
  rw [observablesOfSimpleFunc_eq_sum_indicator]
  exact Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (isSharp_indicator _))

end ProbabilisticTheory.Classical
