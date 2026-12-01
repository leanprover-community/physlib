/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Trace

/-!
# The functional of a trace-class operator

A trace-class operator `T` assigns the value `tr (A T)` to every bounded operator `A`.

## i. Overview

A density operator `ρ` assigns the value `tr (A ρ)` to an observable `A`. In the same way every
trace-class operator `T` defines the linear functional `A ↦ tr (A T)`. This functional determines
`T`, since its value at `|x⟩⟨y|` is the matrix element `⟪y, T x⟫`. If `T` is positive, then its
values at positive operators are nonnegative.

## ii. Key results

- `ContinuousLinearMap.TraceClass.traceFunctional` : the functional `A ↦ tr (A T)`.
- `ContinuousLinearMap.TraceClass.trace_mulRight` : the trace is cyclic.
- `ContinuousLinearMap.TraceClass.traceFunctional_injective` : the functional determines `T`.
- `ContinuousLinearMap.TraceClass.trace_smul_nonneg` : `tr (A T)` is nonnegative for positive
  operators `A` and `T`.

## iii. Table of contents

- A. The functional of a trace-class operator
- B. The trace of a product does not depend on the order
- C. The functional determines the operator
- D. Positive operators have positive functionals

## iv. References

* None.

-/

@[expose] public section

open InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The functional of a trace-class operator -/

/-- The linear functional `A ↦ tr (A T)` on the bounded operators. -/
noncomputable def traceFunctional (T : TraceClass H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  trace ∘ₗ (LinearMap.toSpanSingleton (H →L[ℂ] H) _ T).restrictScalars ℂ

@[simp] lemma traceFunctional_apply (T : TraceClass H) (A : H →L[ℂ] H) :
    traceFunctional T A = trace (A • T) := rfl

/-! ## B. The trace of a product does not depend on the order -/

/-- Multiplication by a bounded operator on the right. -/
def mulRight (A : H →L[ℂ] H) (T : TraceClass H) : TraceClass H :=
  ofOperator (toOperator T * A) <| by
    obtain ⟨_, _, h⟩ := T.isTraceClass
    exact ⟨_, _, h.mul_right A⟩

@[simp] lemma toOperator_mulRight (A : H →L[ℂ] H) (T : TraceClass H) :
    toOperator (mulRight A T) = toOperator T * A := rfl

/-- The trace is cyclic. -/
lemma trace_mulRight (A : H →L[ℂ] H) (T : TraceClass H) :
    trace (mulRight A T) = trace (A • T) := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  rw [trace_eq_tsum (T := mulRight A T) (h.mul_right A), trace_eq_tsum (T := A • T) (h.mul_left A)]
  simp [adjoint_inner_left]

/-! ## C. The functional determines the operator -/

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

/-! ## D. Positive operators have positive functionals -/

/-- The trace of a positive operator is nonnegative. -/
lemma trace_nonneg {T : TraceClass H} (hT : 0 ≤ toOperator T) : 0 ≤ trace T := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  exact (hasSum_trace T b).nonneg fun i => (nonneg_iff_isPositive.mp hT).inner_nonneg_right (b i)

/-- The trace of `A T` is the trace of `√A T √A` for a positive operator `A`. -/
lemma trace_smul_eq_sqrt {A : H →L[ℂ] H} (hA : 0 ≤ A) (T : TraceClass H) :
    trace (A • T) = trace (mulRight (CFC.sqrt A) (CFC.sqrt A • T)) := by
  rw [trace_mulRight, smul_smul, CFC.sqrt_mul_sqrt_self A hA]

/-- The trace of a product of two positive operators is nonnegative. -/
lemma trace_smul_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {T : TraceClass H}
    (hT : 0 ≤ toOperator T) : 0 ≤ trace (A • T) := by
  rw [trace_smul_eq_sqrt hA]
  exact trace_nonneg ((CFC.sqrt_nonneg A).isSelfAdjoint.conjugate_nonneg hT)

end ContinuousLinearMap.TraceClass
