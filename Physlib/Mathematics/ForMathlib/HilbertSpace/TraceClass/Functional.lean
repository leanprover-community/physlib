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

namespace ContinuousLinearMap.TraceClass

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The functional of a trace-class operator -/

/-- The linear functional `A ↦ tr (A T)` on the bounded operators. -/
noncomputable def traceFunctional (T : TraceClass H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  trace ∘ₗ (LinearMap.toSpanSingleton (H →L[ℂ] H) _ T).restrictScalars ℂ

@[simp] lemma traceFunctional_apply (T : TraceClass H) (A : H →L[ℂ] H) :
    traceFunctional T A = trace (A • T) := rfl

/-- The squares `‖√|T| bᵢ‖²` sum to the trace of `|T|` in every Hilbert basis `bᵢ`. -/
lemma hasSum_norm_sqrt_abs_sq (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ‖(CFC.sqrt (CFC.abs (toOperator T)) : H →L[ℂ] H) (b i)‖ ^ 2)
      (trace T.abs).re := by
  simpa only [toOperator_abs, inner_apply_self_eq_norm_sqrt_sq (CFC.abs_nonneg (toOperator T)),
    Complex.reCLM_apply, Complex.ofReal_re] using (hasSum_trace T.abs b).mapL Complex.reCLM

/-- The polar decomposition `T = V √|T| √|T|` writes `T` as the sum of the rank-one operators
`|V √|T| bᵢ⟩⟨√|T| bᵢ|` over a Hilbert basis `bᵢ`. -/
lemma hasRankOneSum_polarFactor (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasRankOneSum
      (polarFactor (toOperator T) ∘ (CFC.sqrt (CFC.abs (toOperator T)) : H →L[ℂ] H) ∘ b)
      ((CFC.sqrt (CFC.abs (toOperator T)) : H →L[ℂ] H) ∘ b) (toOperator T) := by
  have hS := (CFC.sqrt_nonneg (CFC.abs (toOperator T))).isSelfAdjoint.adjoint_eq
  have hs := (hasSum_norm_sqrt_abs_sq T b).summable
  have h := hasRankOneSum_mul b hs (S := CFC.sqrt (CFC.abs (toOperator T))) (by rwa [hS])
  rw [hS, CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _)] at h
  have h' := h.mul_left (polarFactor (toOperator T))
  rwa [polarFactor_mul_abs] at h'

/-- The trace of `A T` is at most `‖A‖` times the trace of `|T|`. -/
lemma norm_trace_smul_le (A : H →L[ℂ] H) (T : TraceClass H) :
    ‖trace (A • T)‖ ≤ ‖A‖ * (trace T.abs).re := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hA : ‖A * polarFactor (toOperator T)‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg A) (norm_polarFactor_le _))
  rw [trace_eq_tsum (T := A • T) ((hasRankOneSum_polarFactor T b).mul_left A)]
  refine tsum_of_norm_bounded ((hasSum_norm_sqrt_abs_sq T b).mul_left ‖A‖) fun i ↦ ?_
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((A * polarFactor (toOperator T)).le_of_opNorm_le hA _) (norm_nonneg _)).trans_eq ?_)
  simp only [Function.comp_apply]
  ring

/-- The continuous functional `A ↦ tr (A T)` on the bounded operators. -/
noncomputable def traceFunctionalCLM : TraceClass H →ₗ[ℂ] StrongDual ℂ (H →L[ℂ] H) where
  toFun T := (traceFunctional T).mkContinuous (trace T.abs).re
    (by simpa [mul_comm] using (norm_trace_smul_le · T))
  map_add' S T := by ext A; simp
  map_smul' z T := by ext A; simp [smul_comm A z T]

@[simp] lemma traceFunctionalCLM_apply (T : TraceClass H) (A : H →L[ℂ] H) :
    traceFunctionalCLM T A = trace (A • T) := rfl

/-! ## B. The functional determines the operator -/

/-- A trace-class operator is determined by its functional. -/
lemma traceFunctional_injective : Function.Injective (traceFunctional (H := H)) := by
  intro S T h
  refine toOperator_injective (ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_)
  simpa [trace_rankOne_smul] using DFunLike.congr_fun h (rankOne ℂ x y)

/-- A trace-class operator is determined by its continuous functional. -/
lemma traceFunctionalCLM_injective : Function.Injective (traceFunctionalCLM (H := H)) :=
  fun _ _ h ↦ traceFunctional_injective (LinearMap.ext fun A ↦ DFunLike.congr_fun h A)

end ContinuousLinearMap.TraceClass
