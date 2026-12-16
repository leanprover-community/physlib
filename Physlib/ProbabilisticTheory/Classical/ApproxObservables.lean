/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.SimpleFunc
public import Physlib.ProbabilisticTheory.Classical.Measurable

/-!
# Approximation of classical observables

Positive classical observables admit increasing approximations with finitely many values.

## i. Overview

Every positive observable is the supremum of an increasing sequence of observables with finitely
many values.

## ii. Key results

- `ProbabilisticTheory.Classical.approxObservables` : increasing approximations with finitely
  many values.
- `ProbabilisticTheory.Classical.isLUB_approxObservables` : a positive observable is their supremum.

## iii. Table of contents

- A. Increasing approximations

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-! ## A. Increasing approximations -/

/-- The increasing approximation of an observable by observables with finitely many values. -/
noncomputable def approxObservables (f : Observables (measurable X)) (n : ℕ) :
    Observables (measurable X) :=
  ofFun (SimpleFunc.realApprox f n) (SimpleFunc.realApprox f n).measurable
    ((SimpleFunc.realApprox f n).map abs).exists_forall_le

lemma monotone_approxObservables (f : Observables (measurable X)) :
    Monotone (approxObservables f) := by
  intro m n h
  exact le_def.mpr (SimpleFunc.monotone_realApprox f h)

/-- A positive observable is the supremum of its increasing approximations. -/
lemma isLUB_approxObservables {f : Observables (measurable X)} (hf : 0 ≤ f) :
    IsLUB (Set.range (approxObservables f)) f := by
  apply isLUB_range_of_apply
  intro x
  apply isLUB_of_tendsto_atTop
  · intro m n h
    exact le_def.mp (monotone_approxObservables f h) x
  · exact SimpleFunc.tendsto_realApprox (measurable_coe f) (by simpa using le_def.mp hf x)

end ProbabilisticTheory.Classical
