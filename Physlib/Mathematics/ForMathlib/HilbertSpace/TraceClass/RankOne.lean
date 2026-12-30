/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Complete

/-!
# Rank-one operators in the trace class

The rank-one operators `|x⟩⟨y|` span a dense subspace of the trace class.

## i. Overview

The rank-one operator `|x⟩⟨y|` is trace class with trace norm `‖x‖ ‖y‖`. The trace of `A |x⟩⟨y|`
is the matrix element `⟪y, A x⟫`. An operator is positive exactly when its traces with the
rank-one projections `|x⟩⟨x|` are positive. Every trace-class operator is a sum of rank-one
operators that converges in the trace norm.

## ii. Key results

- `ContinuousLinearMap.TraceClass.rankOne` : the rank-one operator `|x⟩⟨y|` in the trace class.
- `ContinuousLinearMap.TraceClass.selfRankOne` : the operator `|x⟩⟨x|` as a self-adjoint operator.
- `ContinuousLinearMap.TraceClass.trace_smul_rankOne` : the trace of `A |x⟩⟨y|` is `⟪y, A x⟫`.
- `ContinuousLinearMap.TraceClass.nonneg_iff_trace_smul_rankOne_nonneg` : positivity is tested
  on rank-one projections.
- `ContinuousLinearMap.TraceClass.norm_rankOne` : its trace norm is `‖x‖ ‖y‖`.
- `ContinuousLinearMap.TraceClass.dense_span_rankOne` : the rank-one operators span a dense
  subspace.

## iii. Table of contents

- A. Rank-one operators
- B. The self-adjoint operators `|x⟩⟨x|`
- C. Density of the rank-one operators

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open TopologicalSpace
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Rank-one operators -/

/-- The rank-one operator `|x⟩⟨y|` as a trace-class operator. -/
noncomputable def rankOne (x y : H) : TraceClass H :=
  ofOperator (InnerProductSpace.rankOne ℂ x y) <|
    .of_hasSum (x := Function.const Unit x) (y := Function.const Unit y) .of_finite .of_finite
      (hasSum_unique _)

@[simp]
lemma toOperator_rankOne (x y : H) :
    toOperator (rankOne x y) = InnerProductSpace.rankOne ℂ x y := rfl

variable [CompleteSpace H]

/-- The trace of `A |x⟩⟨y|` is the matrix element `⟪y, A x⟫`. -/
@[simp]
lemma trace_smul_rankOne (A : H →L[ℂ] H) (x y : H) :
    trace (A • rankOne x y) = ⟪y, A x⟫_ℂ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  refine (hasSum_trace _ b).unique ?_
  simpa [inner_smul_right] using b.hasSum_inner_mul_inner y (A x)

/-- An operator is positive exactly when its traces with the rank-one projections `|x⟩⟨x|` are
positive. -/
lemma nonneg_iff_trace_smul_rankOne_nonneg {A : H →L[ℂ] H} :
    0 ≤ A ↔ ∀ x : H, 0 ≤ trace (A • rankOne x x) := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  refine forall_congr' ?_
  intro x
  rw [trace_smul_rankOne, ← star_nonneg_iff (x := ⟪x, A x⟫_ℂ), Complex.star_def, inner_conj_symm,
    Complex.nonneg_iff]
  simp [Complex.ext_iff, eq_comm, and_comm]

/-- On a separable Hilbert space the order of operators is tested on a dense sequence of vectors. -/
lemma le_iff_trace_smul_rankOne_denseSeq_le [SeparableSpace H] {A B : H →L[ℂ] H} :
    A ≤ B ↔ ∀ n, trace (A • rankOne (denseSeq H n) (denseSeq H n)) ≤
      trace (B • rankOne (denseSeq H n) (denseSeq H n)) := by
  simp_rw [← sub_nonneg (b := A), nonneg_iff_trace_smul_rankOne_nonneg, trace_smul_rankOne,
    ← sub_nonneg (b := ⟪_, A _⟫_ℂ), ← inner_sub_right, ← sub_apply]
  refine ⟨fun h n ↦ h _, fun h x ↦ (denseRange_denseSeq H).induction_on x ?_ h⟩
  exact isClosed_le continuous_const (continuous_id.inner (B - A).continuous)

/-- The trace norm of `|x⟩⟨y|` is the product of the norms. -/
@[simp]
lemma norm_rankOne (x y : H) : ‖rankOne x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm (norm_le_of_forall (by positivity) ?_) ?_
  · intro A
    rw [trace_smul_rankOne]
    refine (norm_inner_le_norm y (A x)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg y)]
  · simpa using norm_toOperator_le (rankOne x y)

/-- The rank-one operator `|x⟩⟨y|`, linear in `x` and conjugate-linear in `y`. -/
noncomputable def rankOneL : H →L[ℂ] H →L⋆[ℂ] TraceClass H :=
  (LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) rankOne
    (by simp [← toOperator_injective.eq_iff]) (by simp [← toOperator_injective.eq_iff])
    (by simp [← toOperator_injective.eq_iff])
    (by simp [← toOperator_injective.eq_iff])).mkContinuous₂ 1 (by simp)

@[simp]
lemma rankOneL_apply (x y : H) : rankOneL x y = rankOne x y := rfl

/-! ## B. The self-adjoint operators `|x⟩⟨x|` -/

/-- The rank-one operator `|x⟩⟨x|` as a self-adjoint operator. -/
noncomputable def selfRankOne (x : H) : selfAdjoint (H →L[ℂ] H) :=
  ⟨InnerProductSpace.rankOne ℂ x x, (InnerProductSpace.isPositive_rankOne_self x).isSelfAdjoint⟩

@[simp]
lemma coe_selfRankOne (x : H) :
    (selfRankOne x : H →L[ℂ] H) = InnerProductSpace.rankOne ℂ x x := rfl

lemma selfRankOne_nonneg (x : H) : 0 ≤ selfRankOne x :=
  nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self x)

/-! ## C. Density of the rank-one operators -/

/-- A sum of rank-one operators converges in the trace norm. -/
lemma hasSum_rankOne {x y : κ → H} {T : TraceClass H} (h : HasRankOneSum x y (toOperator T)) :
    HasSum (fun k ↦ rankOne (x k) (y k)) T := by
  have hs : Summable fun k ↦ rankOne (x k) (y k) := by
    refine .of_norm_bounded (h.left.add h.right) ?_
    intro k
    rw [norm_rankOne]
    nlinarith [sq_nonneg (‖x k‖ - ‖y k‖)]
  refine hs.hasSum_iff.mpr (toOperator_injective ?_)
  exact (hs.hasSum.mapL toOperatorL).unique h.hasSum

/-- The rank-one operators span a dense subspace of the trace class. -/
lemma dense_span_rankOne :
    Dense (Submodule.span ℂ (Set.range (Function.uncurry (rankOne (H := H)))) :
      Set (TraceClass H)) := by
  intro T
  obtain ⟨x, y, h⟩ := T.isTraceClass
  refine mem_closure_of_tendsto (hasSum_rankOne h) (.of_forall ?_)
  intro s
  refine Submodule.sum_mem _ ?_
  intro k _
  exact Submodule.subset_span (Set.mem_range_self (x k, y k))

end ContinuousLinearMap.TraceClass
