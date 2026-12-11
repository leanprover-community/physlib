/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Functional

/-!
# The trace norm

The trace norm of `T` is the norm of the functional `A ↦ tr (A T)` on the bounded operators.

## i. Overview

The functional `A ↦ tr (A T)` determines `T`, so its operator norm is a norm on the trace class.
This norm equals `tr |T|`. For a positive operator it equals `tr T`.

The trace norm is at least the operator norm. Adjoints preserve it and multiplication by a bounded
operator `A` on either side increases it by at most the factor `‖A‖`.

## ii. Key results

- `ContinuousLinearMap.TraceClass.isometry_traceFunctional` : the trace functional is an isometry.
- `ContinuousLinearMap.TraceClass.norm_eq_trace_abs` : the trace norm is the trace of `|T|`.
- `ContinuousLinearMap.TraceClass.continuous_trace` : the trace is continuous in the trace norm.
- `ContinuousLinearMap.TraceClass.norm_toOperator_le` : the operator norm is at most the trace norm.
- `ContinuousLinearMap.TraceClass.norm_operator_smul_le` : the estimate `‖A T‖ ≤ ‖A‖ ‖T‖`.
- `ContinuousLinearMap.TraceClass.norm_mulRight_le` : the estimate `‖T A‖ ≤ ‖T‖ ‖A‖`.

## iii. Table of contents

- A. The trace norm
- B. Comparison with the operator norm
- C. Adjoints and products

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The trace norm -/

noncomputable instance : NormedAddCommGroup (TraceClass H) :=
  .induced _ _ traceFunctional traceFunctional_injective

noncomputable instance : NormedSpace ℂ (TraceClass H) := .induced ℂ _ _ traceFunctional

/-- The trace norm of `T` is the norm of its functional. -/
@[simp] lemma norm_traceFunctional (T : TraceClass H) : ‖traceFunctional T‖ = ‖T‖ := rfl

/-- The functional of a trace-class operator is an isometry in the trace norm. -/
lemma isometry_traceFunctional : Isometry (traceFunctional (H := H)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_traceFunctional

/-- The trace norm bounds the trace of `A T`. -/
lemma norm_trace_smul_le_norm (A : H →L[ℂ] H) (T : TraceClass H) :
    ‖trace (A • T)‖ ≤ ‖T‖ * ‖A‖ :=
  (traceFunctional T).le_opNorm A

/-- The trace norm is the smallest bound of the functional. -/
lemma norm_le_of_forall {T : TraceClass H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A : H →L[ℂ] H, ‖trace (A • T)‖ ≤ C * ‖A‖) : ‖T‖ ≤ C :=
  (traceFunctional T).opNorm_le_bound hC h

/-- The trace norm is the trace of the absolute value. -/
lemma norm_eq_trace_abs (T : TraceClass H) : ‖T‖ = (trace T.abs).re := by
  refine le_antisymm (norm_le_of_forall ?_ ?_) ?_
  · exact (Complex.nonneg_iff.mp (trace_nonneg (by simp [CFC.abs_nonneg]))).1
  · exact (norm_trace_smul_le · T)
  · refine (Complex.re_le_norm _).trans ((norm_trace_smul_le_norm _ T).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg T) ((norm_star _).trans_le (norm_polarFactor_le _))

/-- The trace norm of a positive operator is its trace. -/
lemma norm_eq_trace_of_nonneg {T : TraceClass H} (hT : 0 ≤ toOperator T) :
    ‖T‖ = (trace T).re := by
  rw [norm_eq_trace_abs,
    show T.abs = T from toOperator_injective (by simp [CFC.abs_of_nonneg _ hT])]

/-- The trace is at most the trace norm. -/
lemma norm_trace_le (T : TraceClass H) : ‖trace T‖ ≤ ‖T‖ := by
  simpa using (norm_trace_smul_le_norm 1 T).trans
    (mul_le_of_le_one_right (norm_nonneg T) (norm_id_le (𝕜 := ℂ) (E := H)))

/-- The trace is continuous in the trace norm. -/
lemma continuous_trace : Continuous (trace (H := H)) :=
  AddMonoidHomClass.continuous_of_bound trace 1 (by simpa using norm_trace_le)

/-! ## B. Comparison with the operator norm -/

/-- The operator norm is at most the trace norm. -/
lemma norm_toOperator_le (T : TraceClass H) : ‖toOperator T‖ ≤ ‖T‖ := by
  refine (toOperator T).opNorm_le_of_re_inner_le (norm_nonneg T) ?_
  intro x y hx hy
  rw [← inner_conj_symm, RCLike.conj_re, ← trace_rankOne_smul]
  refine (RCLike.re_le_norm _).trans ((norm_trace_smul_le_norm _ T).trans_eq ?_)
  rw [norm_rankOne, hx, hy, one_mul, mul_one]

/-- The inclusion of the trace class into the bounded operators is continuous. -/
noncomputable def toOperatorL : TraceClass H →L[ℂ] H →L[ℂ] H :=
  (toOperator.restrictScalars ℂ).mkContinuous 1 (by simpa using norm_toOperator_le)

@[simp] lemma toOperatorL_apply (T : TraceClass H) : toOperatorL T = toOperator T := rfl

/-! ## C. Adjoints and products -/

instance : NormedStarGroup (TraceClass H) where
  norm_star_le T := by
    refine norm_le_of_forall (norm_nonneg T) ?_
    intro A
    have h : A • star T = star (mulRight (star A) T) := toOperator_injective (by simp)
    rw [h, trace_star, norm_star, trace_mulRight, ← norm_star A]
    exact norm_trace_smul_le_norm (star A) T

/-- Multiplication on the left increases the trace norm by at most the operator norm. -/
lemma norm_operator_smul_le (A : H →L[ℂ] H) (T : TraceClass H) : ‖A • T‖ ≤ ‖A‖ * ‖T‖ := by
  refine norm_le_of_forall (by positivity) ?_
  intro B
  rw [smul_smul]
  exact (norm_trace_smul_le_norm _ T).trans ((mul_le_mul_of_nonneg_left (norm_mul_le B A)
    (norm_nonneg T)).trans_eq (by ring))

/-- Multiplication on the right increases the trace norm by at most the operator norm. -/
lemma norm_mulRight_le (A : H →L[ℂ] H) (T : TraceClass H) : ‖mulRight A T‖ ≤ ‖T‖ * ‖A‖ := by
  have h : star (mulRight A T) = star A • star T := toOperator_injective (by simp)
  simpa only [← h, norm_star, mul_comm] using norm_operator_smul_le (star A) (star T)

end ContinuousLinearMap.TraceClass
