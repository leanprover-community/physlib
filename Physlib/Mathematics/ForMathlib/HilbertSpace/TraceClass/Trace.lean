/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Trace
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Ideal
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The trace of a trace-class operator

The trace is the sum of the diagonal entries in any Hilbert basis.

## i. Overview

A trace-class operator is a sum of rank-one operators `T = ∑ |xₙ⟩⟨yₙ|`. Its diagonal entries sum to
`∑ ⟪yₙ, xₙ⟫` in every Hilbert basis, so the trace does not depend on the basis. In finite
dimensions it is the usual trace.

## ii. Key results

- `ContinuousLinearMap.TraceClass.trace` : the trace as a linear map.
- `ContinuousLinearMap.TraceClass.hasSum_trace` : the trace in any Hilbert basis.
- `ContinuousLinearMap.TraceClass.trace_eq_linearMap_trace` : the trace in finite dimensions.
- `ContinuousLinearMap.TraceClass.trace_star` : the trace of the adjoint.
- `ContinuousLinearMap.TraceClass.trace_rankOne_smul` : the trace against a rank-one operator.
- `ContinuousLinearMap.TraceClass.trace_mulRight` : cyclicity of the trace.
- `ContinuousLinearMap.TraceClass.trace_smul_nonneg` : positivity of the trace pairing.

## iii. Table of contents

- A. The trace
- B. Traces of products

## iv. References

* None.

-/

@[expose] public section

open InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The trace -/

/-- The trace of a trace-class operator. -/
noncomputable def trace : TraceClass H →ₗ[ℂ] ℂ :=
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  { toFun T := ∑' i, ⟪b i, toOperator T (b i)⟫_ℂ
    map_add' S T := by
      simpa [inner_add_right] using
        (S.isTraceClass.summable_inner b).tsum_add (T.isTraceClass.summable_inner b)
    map_smul' z T := by
      simpa [inner_smul_right] using (T.isTraceClass.summable_inner b).tsum_mul_left z }

/-- The trace of a sum of rank-one operators `|xₙ⟩⟨yₙ|` is the sum of `⟪yₙ, xₙ⟫`. -/
lemma trace_eq_tsum {x y : κ → H} {T : TraceClass H} (h : HasRankOneSum x y (toOperator T)) :
    trace T = ∑' n, ⟪y n, x n⟫_ℂ :=
  (h.hasSum_inner _).tsum_eq

/-- The trace is the sum of the diagonal entries in any Hilbert basis. -/
lemma hasSum_trace (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ⟪b i, toOperator T (b i)⟫_ℂ) (trace T) := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  rw [trace_eq_tsum h]
  exact h.hasSum_inner b

/-- In finite dimensions the trace is the usual trace. -/
lemma trace_eq_linearMap_trace [FiniteDimensional ℂ H] (T : TraceClass H) :
    trace T = LinearMap.trace ℂ H (toOperator T).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)]
  refine (hasSum_trace T (stdOrthonormalBasis ℂ H).toHilbertBasis).unique ?_
  simpa using hasSum_fintype _

/-- The trace of the adjoint is the complex conjugate of the trace. -/
@[simp] lemma trace_star (T : TraceClass H) : trace (star T) = star (trace T) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  refine (hasSum_trace (star T) b).unique ?_
  simpa [star_eq_adjoint, adjoint_inner_right] using (hasSum_trace T b).star

/-! ## B. Traces of products -/

/-- The trace of `|x⟩⟨y| T` is the matrix element `⟪y, T x⟫`. -/
lemma trace_rankOne_smul (T : TraceClass H) (x y : H) :
    trace (rankOne ℂ x y • T) = ⟪y, toOperator T x⟫_ℂ := by
  obtain ⟨u, v, h⟩ := T.isTraceClass
  rw [trace_eq_tsum (T := rankOne ℂ x y • T) (h.mul_left _)]
  simpa [inner_smul_right, mul_comm] using
    (h.hasSum.mapL ((innerSL ℂ y).comp (apply ℂ H x))).tsum_eq

/-- The trace is cyclic. -/
lemma trace_mulRight (A : H →L[ℂ] H) (T : TraceClass H) :
    trace (mulRight A T) = trace (A • T) := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  rw [trace_eq_tsum (T := mulRight A T) (h.mul_right A), trace_eq_tsum (T := A • T) (h.mul_left A)]
  simp [adjoint_inner_left]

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
