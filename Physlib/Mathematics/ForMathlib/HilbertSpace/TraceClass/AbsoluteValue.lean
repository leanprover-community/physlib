/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.PolarDecomposition
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Ideal

/-!
# The absolute value of a trace-class operator

An operator `T` is trace class exactly when the diagonal sum of `|T|` is finite.

## i. Overview

A positive operator is trace class exactly when the sum of its diagonal entries in a Hilbert basis
is finite. The polar decomposition gives `T = V |T|` and `|T| = V⋆ T`, so `T` is trace class
exactly when the positive operator `|T|` is trace class.

## ii. Key results

- `ContinuousLinearMap.TraceClass.abs` : the absolute value `|T|` as a trace-class operator.
- `ContinuousLinearMap.IsTraceClass.iff_summable_of_nonneg` : positive trace-class operators.
- `ContinuousLinearMap.IsTraceClass.abs_iff` : `|T|` is trace class exactly when `T` is.
- `ContinuousLinearMap.IsTraceClass.iff_summable_abs` : trace-class operators by the diagonal sum
  of their absolute value.

## iii. Table of contents

- A. The trace-class absolute value
- B. Positive operators
- C. The absolute value

## iv. References

-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-! ## A. The trace-class absolute value -/

/-- The absolute value `|T|` of a trace-class operator `T` as a trace-class operator. -/
noncomputable def TraceClass.abs (T : TraceClass H) : TraceClass H :=
  star (polarFactor (TraceClass.toOperator T)) • T

/-- The operator of `|T|` is the absolute value of the operator of `T`. -/
@[simp] lemma TraceClass.toOperator_abs (T : TraceClass H) :
    TraceClass.toOperator T.abs = CFC.abs (TraceClass.toOperator T) :=
  star_polarFactor_mul_self _

/-! ## B. Positive operators -/

/-- The diagonal entry `⟪v, T v⟫` of a positive operator is `‖√T v‖²`. -/
lemma inner_apply_self_eq_norm_sqrt_sq (hT : 0 ≤ T) (v : H) :
    ⟪v, T v⟫_ℂ = ((‖CFC.sqrt T v‖ ^ 2 : ℝ) : ℂ) := by
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  calc
    _ = ⟪CFC.sqrt T v, CFC.sqrt T v⟫_ℂ := by
      simpa only [hS, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self T hT] using
        adjoint_inner_right (CFC.sqrt T) v (CFC.sqrt T v)
    _ = _ := by exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

namespace IsTraceClass

/-- A positive operator is trace class exactly when its diagonal sum is finite. -/
lemma iff_summable_of_nonneg (hT : 0 ≤ T) (b : HilbertBasis ι ℂ H) :
    T.IsTraceClass ↔ Summable fun i ↦ ⟪b i, T (b i)⟫_ℂ := by
  refine ⟨fun ⟨_, _, h⟩ ↦ (h.hasSum_inner b).summable, fun h ↦ ?_⟩
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  simp only [inner_apply_self_eq_norm_sqrt_sq hT, Complex.summable_ofReal] at h
  rw [← CFC.sqrt_mul_sqrt_self T hT]
  exact mul b h (by rwa [hS])

/-! ## C. The absolute value -/

/-- The absolute value of an operator is trace class exactly when the operator is. -/
lemma abs_iff : (CFC.abs T).IsTraceClass ↔ T.IsTraceClass := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← polarFactor_mul_abs T]
    exact (traceClassIdeal H).smul_mem _ h
  · rw [← star_polarFactor_mul_self]
    exact (traceClassIdeal H).smul_mem _ h

/-- An operator is trace class exactly when the diagonal sum of its absolute value is finite. -/
lemma iff_summable_abs (b : HilbertBasis ι ℂ H) :
    T.IsTraceClass ↔ Summable fun i ↦ ⟪b i, CFC.abs T (b i)⟫_ℂ := by
  rw [← abs_iff, iff_summable_of_nonneg (CFC.abs_nonneg T) b]

end IsTraceClass

end ContinuousLinearMap
