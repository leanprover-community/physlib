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
exactly when the positive operator `|T|` is trace class. For a trace-class operator the
decomposition `T = V √|T| √|T|` writes `T` as a sum of rank-one operators over any Hilbert basis.

## ii. Key results

- `ContinuousLinearMap.IsTraceClass.iff_summable_of_nonneg` : positive trace-class operators.
- `ContinuousLinearMap.IsTraceClass.abs_iff` : `|T|` is trace class exactly when `T` is.
- `ContinuousLinearMap.IsTraceClass.iff_summable_abs` : trace-class operators by the diagonal sum
  of their absolute value.
- `ContinuousLinearMap.TraceClass.abs` : the absolute value of a trace-class operator.
- `ContinuousLinearMap.TraceClass.hasRankOneSum_polarFactor` : the polar decomposition as a sum of
  rank-one operators.

## iii. Table of contents

- A. Positive operators
- B. The absolute value
- C. The absolute value in the trace class

## iv. References

-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap

open TraceClass

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-! ## A. Positive operators -/

/-- The diagonal entry `⟪v, T v⟫` of a positive operator is `‖√T v‖²`. -/
lemma inner_apply_self_eq_norm_sqrt_sq (hT : 0 ≤ T) (v : H) :
    ⟪v, T v⟫_ℂ = ((‖CFC.sqrt T v‖ ^ 2 : ℝ) : ℂ) := by
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  calc
    _ = ⟪CFC.sqrt T v, CFC.sqrt T v⟫_ℂ := by
      simpa only [hS, ← mul_apply_eq_comp, CFC.sqrt_mul_sqrt_self T hT] using
        adjoint_inner_right (CFC.sqrt T) v (CFC.sqrt T v)
    _ = _ := by exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

/-- A positive operator is trace class exactly when its diagonal sum is finite. -/
lemma IsTraceClass.iff_summable_of_nonneg (hT : 0 ≤ T) (b : HilbertBasis ι ℂ H) :
    T.IsTraceClass ↔ Summable fun i ↦ ⟪b i, T (b i)⟫_ℂ := by
  refine ⟨fun ⟨_, _, h⟩ ↦ (h.hasSum_inner b).summable, fun h ↦ ?_⟩
  have hS := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  simp only [inner_apply_self_eq_norm_sqrt_sq hT, Complex.summable_ofReal] at h
  rw [← CFC.sqrt_mul_sqrt_self T hT]
  exact IsTraceClass.mul b h (by rwa [hS])

/-! ## B. The absolute value -/

/-- The absolute value of an operator is trace class exactly when the operator is. -/
lemma IsTraceClass.abs_iff : (CFC.abs T).IsTraceClass ↔ T.IsTraceClass := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← polarFactor_mul_abs T]
    exact (traceClassIdeal H).smul_mem _ h
  · rw [← star_polarFactor_mul_self]
    exact (traceClassIdeal H).smul_mem _ h

/-- An operator is trace class exactly when the diagonal sum of its absolute value is finite. -/
lemma IsTraceClass.iff_summable_abs (b : HilbertBasis ι ℂ H) :
    T.IsTraceClass ↔ Summable fun i ↦ ⟪b i, CFC.abs T (b i)⟫_ℂ := by
  rw [← abs_iff, iff_summable_of_nonneg (CFC.abs_nonneg T) b]

/-! ## C. The absolute value in the trace class -/

/-- The absolute value of a trace-class operator as an element of the trace class. -/
noncomputable def TraceClass.abs (A : TraceClass H) : TraceClass H :=
  star (polarFactor (TraceClass.toOperator A)) • A

@[simp] lemma TraceClass.toOperator_abs (A : TraceClass H) :
    TraceClass.toOperator A.abs = CFC.abs (TraceClass.toOperator A) :=
  star_polarFactor_mul_self _

/-- The polar decomposition `T = V |T|` writes a trace-class operator as the sum of the rank-one
operators `|V √|T| bᵢ⟩⟨√|T| bᵢ|` over a Hilbert basis `bᵢ`. -/
lemma TraceClass.hasRankOneSum_polarFactor (A : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasRankOneSum
      (polarFactor (toOperator A) ∘ (CFC.sqrt (CFC.abs (toOperator A)) : H →L[ℂ] H) ∘ b)
      ((CFC.sqrt (CFC.abs (toOperator A)) : H →L[ℂ] H) ∘ b) (toOperator A) := by
  have hb := (IsTraceClass.iff_summable_abs b).mp A.isTraceClass
  set T := toOperator A
  simp only [inner_apply_self_eq_norm_sqrt_sq (CFC.abs_nonneg T), Complex.summable_ofReal] at hb
  have hS := (CFC.sqrt_nonneg (CFC.abs T)).isSelfAdjoint.adjoint_eq
  have h := (hasRankOneSum_mul b hb (S := CFC.sqrt (CFC.abs T)) (by rwa [hS])).mul_left
    (polarFactor T)
  rw [CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg T), hS, polarFactor_mul_abs] at h
  exact h

end ContinuousLinearMap
