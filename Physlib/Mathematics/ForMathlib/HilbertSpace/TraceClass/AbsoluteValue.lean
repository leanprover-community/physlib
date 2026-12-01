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

- `ContinuousLinearMap.IsTraceClass.iff_summable_of_nonneg` : positive trace-class operators.
- `ContinuousLinearMap.IsTraceClass.abs_iff` : `|T|` is trace class exactly when `T` is.
- `ContinuousLinearMap.IsTraceClass.iff_summable_abs` : trace-class operators by the diagonal sum
  of their absolute value.

## iii. Table of contents

- A. Positive operators
- B. The absolute value

## iv. References

* None.

-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.IsTraceClass

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-! ## A. Positive operators -/

/-- A diagonal entry of a positive operator is the squared norm of its square root. -/
lemma _root_.ContinuousLinearMap.inner_apply_self_of_nonneg (hT : 0 ≤ T) (v : H) :
    ⟪v, T v⟫_ℂ = ((‖CFC.sqrt T v‖ ^ 2 : ℝ) : ℂ) := by
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self T hT]
  rw [mul_apply_eq_comp, ← hS.isSymmetric.apply_clm]
  exact_mod_cast inner_self_eq_norm_sq_to_K _

/-- A positive operator is trace class exactly when its diagonal sum is finite. -/
lemma iff_summable_of_nonneg (hT : 0 ≤ T) (b : HilbertBasis ι ℂ H) :
    T.IsTraceClass ↔ Summable fun i ↦ ⟪b i, T (b i)⟫_ℂ := by
  refine ⟨fun ⟨_, _, h⟩ ↦ (h.hasSum_inner b).summable, fun h ↦ ?_⟩
  simp only [inner_apply_self_of_nonneg hT, Complex.summable_ofReal] at h
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  rw [← CFC.sqrt_mul_sqrt_self T hT]
  exact mul b h (by rwa [hS])

/-! ## B. The absolute value -/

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

end ContinuousLinearMap.IsTraceClass
