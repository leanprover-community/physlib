/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.AbsoluteValue
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Trace

/-!
# The functional of a trace-class operator

A trace-class operator `T` assigns the value `tr (A T)` to every bounded operator `A`.

## i. Overview

The polar decomposition `T = V |T|` bounds the functional by `‖tr (A T)‖ ≤ ‖A‖ tr |T|`, so it is
continuous. Knowing a trace-class operator `T` is
equivalent to knowing its functional `A ↦ tr (A T)`.

## ii. Key results

- `ContinuousLinearMap.TraceClass.norm_trace_smul_le` : the bound `‖tr (A T)‖ ≤ ‖A‖ tr |T|`.
- `ContinuousLinearMap.TraceClass.traceFunctional` : the continuous functional `A ↦ tr (A T)`.
- `ContinuousLinearMap.TraceClass.traceFunctional_injective` : the functional determines `T`.

## iii. Table of contents

- A. The bound of the functional
- B. The functional of a trace-class operator
- C. The functional determines the operator

## iv. References

-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The bound of the functional -/

/-- The trace of `A T` is at most `‖A‖` times the trace of `|T|`. The polar decomposition
`T = V √|T| √|T|` writes `T` as the sum of the rank-one operators `|V √|T| bᵢ⟩⟨√|T| bᵢ|` over a
Hilbert basis `bᵢ`, and `∑ ‖√|T| bᵢ‖²` is the trace of `|T|`. -/
lemma norm_trace_smul_le (A : H →L[ℂ] H) (T : TraceClass H) :
    ‖trace (A • T)‖ ≤ ‖A‖ * (trace T.abs).re := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  set S : H →L[ℂ] H := CFC.sqrt (CFC.abs (toOperator T))
  have hS : S.adjoint = S := (CFC.sqrt_nonneg _).isSelfAdjoint.adjoint_eq
  have hsum : HasSum (fun i ↦ ‖S (b i)‖ ^ 2) (trace T.abs).re := by
    simpa only [toOperator_abs, inner_apply_self_eq_norm_sqrt_sq (CFC.abs_nonneg (toOperator T)),
      Complex.reCLM_apply, Complex.ofReal_re] using (hasSum_trace T.abs b).mapL Complex.reCLM
  have hT : HasRankOneSum (polarFactor (toOperator T) ∘ S ∘ b) (S ∘ b) (toOperator T) := by
    have h := (hasRankOneSum_mul b hsum.summable (S := S) (by rw [hS]; exact hsum.summable))
    rw [hS, CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _)] at h
    have h' := h.mul_left (polarFactor (toOperator T))
    rwa [polarFactor_mul_abs] at h'
  rw [trace_eq_tsum (T := A • T) (hT.mul_left A)]
  refine tsum_of_norm_bounded (hsum.mul_left ‖A‖) fun i ↦ ?_
  have hA : ‖A * polarFactor (toOperator T)‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg A) (norm_polarFactor_le _))
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((A * polarFactor (toOperator T)).le_of_opNorm_le hA _) (norm_nonneg _)).trans_eq ?_)
  simp only [Function.comp_apply]
  ring

/-! ## B. The functional of a trace-class operator -/

/-- The continuous functional `A ↦ tr (A T)` on the bounded operators. -/
noncomputable def traceFunctional : TraceClass H →ₗ[ℂ] StrongDual ℂ (H →L[ℂ] H) where
  toFun T := (trace ∘ₗ (LinearMap.toSpanSingleton (H →L[ℂ] H) _ T).restrictScalars ℂ).mkContinuous
    (trace T.abs).re (by simpa [mul_comm] using (norm_trace_smul_le · T))
  map_add' S T := by ext A; simp
  map_smul' z T := by ext A; simp [smul_comm A z T]

@[simp] lemma traceFunctional_apply (T : TraceClass H) (A : H →L[ℂ] H) :
    traceFunctional T A = trace (A • T) := rfl

/-! ## C. The functional determines the operator -/

/-- A trace-class operator is determined by its functional. -/
lemma traceFunctional_injective : Function.Injective (traceFunctional (H := H)) := by
  intro S T h
  refine toOperator_injective (ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_)
  simpa [trace_rankOne_smul] using DFunLike.congr_fun h (rankOne ℂ x y)

end ContinuousLinearMap.TraceClass
