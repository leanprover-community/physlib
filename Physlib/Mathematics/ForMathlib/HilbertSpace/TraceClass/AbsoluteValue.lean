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
exactly when the positive operator `|T|` is trace class. Every trace-class operator is a linear
combination of positive ones.

## ii. Key results

- `ContinuousLinearMap.TraceClass.abs` : the absolute value `|T|` as a trace-class operator.
- `ContinuousLinearMap.TraceClass.span_nonneg` : the positive operators span the trace class.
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

open scoped ComplexOrder ComplexStarModule InnerProductSpace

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

/-- The positive trace-class operators span the trace class. -/
lemma TraceClass.span_nonneg :
    Submodule.span ℂ {T : TraceClass H | 0 ≤ TraceClass.toOperator T} = ⊤ := by
  have hspan {T : TraceClass H} (hT : IsSelfAdjoint T) :
      T ∈ Submodule.span ℂ {T : TraceClass H | 0 ≤ TraceClass.toOperator T} := by
    have hT' : IsSelfAdjoint (TraceClass.toOperator T) := congrArg TraceClass.toOperator hT
    have h : (2 : ℂ)⁻¹ • ((T.abs + T) - (T.abs - T)) = T := by module
    rw [← h]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ?_)
      (Submodule.subset_span ?_))
    · rw [Set.mem_ofPred_eq, map_add, TraceClass.toOperator_abs, CFC.abs_add_self _ hT']
      exact nsmul_nonneg (CFC.posPart_nonneg _) 2
    · rw [Set.mem_ofPred_eq, map_sub, TraceClass.toOperator_abs, CFC.abs_sub_self _ hT']
      exact nsmul_nonneg (CFC.negPart_nonneg _) 2
  refine top_unique fun T _ ↦ ?_
  rw [← realPart_add_I_smul_imaginaryPart T]
  exact Submodule.add_mem _ (hspan (ℜ T).2) (Submodule.smul_mem _ _ (hspan (ℑ T).2))

namespace IsTraceClass

/-! ## B. Positive operators -/

/-- A positive operator is trace class exactly when its diagonal sum is finite. -/
lemma iff_summable_of_nonneg (hT : 0 ≤ T) (b : HilbertBasis ι ℂ H) :
    T.IsTraceClass ↔ Summable fun i ↦ ⟪b i, T (b i)⟫_ℂ := by
  refine ⟨fun ⟨_, _, h⟩ ↦ (h.hasSum_inner b).summable, fun h ↦ ?_⟩
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  have hdiag (v : H) : ⟪v, T v⟫_ℂ = Complex.ofReal (‖CFC.sqrt T v‖ ^ 2) := by
    calc
      _ = ⟪CFC.sqrt T v, CFC.sqrt T v⟫_ℂ := by
        simpa only [hS, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self T hT] using
          adjoint_inner_right (CFC.sqrt T) v (CFC.sqrt T v)
      _ = _ := by exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  simp only [hdiag, Complex.summable_ofReal] at h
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
