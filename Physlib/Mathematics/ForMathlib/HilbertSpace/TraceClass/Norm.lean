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

## ii. Key results

- `ContinuousLinearMap.TraceClass.isometry_traceFunctional` : the trace functional is an isometry.
- `ContinuousLinearMap.TraceClass.norm_eq_trace_abs` : the trace norm is the trace of `|T|`.
- `ContinuousLinearMap.TraceClass.continuous_trace` : the trace is continuous in the trace norm.

## iii. Table of contents

- A. The trace norm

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

end ContinuousLinearMap.TraceClass
