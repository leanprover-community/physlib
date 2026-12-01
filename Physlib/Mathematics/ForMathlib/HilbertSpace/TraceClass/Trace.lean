/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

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

## iii. Table of contents

- A. The trace

## iv. References

* None.

-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. The trace -/

/-- The diagonal of a trace-class operator is summable in every Hilbert basis. -/
lemma summable_inner (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    Summable fun i ↦ ⟪b i, toOperator T (b i)⟫_ℂ := by
  obtain ⟨_, _, h⟩ := T.isTraceClass
  exact (h.hasSum_inner b).summable

variable [CompleteSpace H]

/-- The trace of a trace-class operator. -/
noncomputable def trace : TraceClass H →ₗ[ℂ] ℂ :=
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  { toFun T := ∑' i, ⟪b i, toOperator T (b i)⟫_ℂ
    map_add' S T := by
      simpa [inner_add_right] using
        (S.summable_inner b).tsum_add (T.summable_inner b)
    map_smul' z T := by
      simpa [inner_smul_right] using (T.summable_inner b).tsum_mul_left z }

/-- The trace of a sum of rank-one operators `|xₙ⟩⟨yₙ|` is the sum of `⟪yₙ, xₙ⟫`. -/
lemma trace_eq_tsum {x y : ℕ → H} {T : TraceClass H} (h : HasRankOneSum x y (toOperator T)) :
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

end ContinuousLinearMap.TraceClass
