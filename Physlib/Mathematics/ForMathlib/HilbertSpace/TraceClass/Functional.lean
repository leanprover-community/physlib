/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Trace

/-!
# The functional of a trace-class operator

A trace-class operator `T` assigns the value `tr (A T)` to every bounded operator `A`.

## i. Overview

Knowing a trace-class operator `T` is equivalent to knowing its functional `A ↦ tr (A T)`.

## ii. Key results

- `ContinuousLinearMap.TraceClass.traceFunctional` : the functional `A ↦ tr (A T)`.
- `ContinuousLinearMap.TraceClass.traceFunctional_injective` : the functional determines `T`.
- `ContinuousLinearMap.TraceClass.isometry_traceFunctional` : the trace norm is the norm of the
  functional.

## iii. Table of contents

- A. The functional of a trace-class operator
- B. The functional determines the operator
- C. The trace norm

## iv. References

-/

@[expose] public section

open InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The functional of a trace-class operator -/

/-- The continuous linear functional `A ↦ tr (A T)` on the bounded operators. -/
noncomputable def traceFunctional : TraceClass H →ₗ[ℂ] StrongDual ℂ (H →L[ℂ] H) where
  toFun T := (trace ∘ₗ (LinearMap.toSpanSingleton (H →L[ℂ] H) _ T).restrictScalars ℂ).mkContinuous
    (trace T.abs).re (by simpa using (norm_trace_smul_le · T))
  map_add' S T := by ext A; simp
  map_smul' z T := by ext A; simp [smul_comm A z T]

@[simp] lemma traceFunctional_apply (T : TraceClass H) (A : H →L[ℂ] H) :
    traceFunctional T A = trace (A • T) := rfl

/-! ## B. The functional determines the operator -/

/-- A trace-class operator is determined by its functional. -/
lemma traceFunctional_injective : Function.Injective (traceFunctional (H := H)) := by
  intro S T h
  refine toOperator_injective (ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_)
  simpa [trace_rankOne_smul] using DFunLike.congr_fun h (rankOne ℂ x y)

/-! ## C. The trace norm -/

noncomputable instance : NormedAddCommGroup (TraceClass H) :=
  .induced _ _ traceFunctional traceFunctional_injective

noncomputable instance : NormedSpace ℂ (TraceClass H) := .induced ℂ _ _ traceFunctional

/-- The trace norm of `T` is the norm of its functional. -/
@[simp] lemma norm_traceFunctional (T : TraceClass H) : ‖traceFunctional T‖ = ‖T‖ := rfl

/-- The functional of a trace-class operator is an isometry in the trace norm. -/
lemma isometry_traceFunctional : Isometry (traceFunctional (H := H)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_traceFunctional

end ContinuousLinearMap.TraceClass
