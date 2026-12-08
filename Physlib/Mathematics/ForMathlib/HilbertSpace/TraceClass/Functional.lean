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

## iii. Table of contents

- A. The functional of a trace-class operator
- B. The functional determines the operator

## iv. References

-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The functional of a trace-class operator -/

/-- The linear functional `A ↦ tr (A T)` on the bounded operators. -/
noncomputable def traceFunctional (T : TraceClass H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  trace ∘ₗ (LinearMap.toSpanSingleton (H →L[ℂ] H) _ T).restrictScalars ℂ

@[simp] lemma traceFunctional_apply (T : TraceClass H) (A : H →L[ℂ] H) :
    traceFunctional T A = trace (A • T) := rfl

/-! ## B. The functional determines the operator -/

/-- The trace of `|x⟩⟨y| T` is the matrix element `⟪y, T x⟫`. -/
lemma trace_rankOne_smul (T : TraceClass H) (x y : H) :
    trace (rankOne ℂ x y • T) = ⟪y, toOperator T x⟫_ℂ := by
  obtain ⟨u, v, h⟩ := T.isTraceClass
  rw [trace_eq_tsum (T := rankOne ℂ x y • T) (h.mul_left _)]
  simpa [inner_smul_right, mul_comm] using
    (h.hasSum.mapL ((innerSL ℂ y).comp (apply ℂ H x))).tsum_eq

/-- A trace-class operator is determined by its functional. -/
lemma traceFunctional_injective : Function.Injective (traceFunctional (H := H)) := by
  intro S T h
  refine toOperator_injective (ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_)
  simpa [trace_rankOne_smul] using DFunLike.congr_fun h (rankOne ℂ x y)

end ContinuousLinearMap.TraceClass
