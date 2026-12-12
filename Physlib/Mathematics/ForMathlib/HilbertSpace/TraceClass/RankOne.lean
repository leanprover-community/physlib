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

The rank-one operator `|x⟩⟨y|` is trace class with trace norm `‖x‖ ‖y‖`. Its trace against a
bounded operator `A` is the matrix element `⟪y, A x⟫`. A trace-class operator is a sum of rank-one
operators and this sum converges in the trace norm, so the rank-one operators span a dense
subspace.

## ii. Key results

- `ContinuousLinearMap.TraceClass.rankOne` : the rank-one operator `|x⟩⟨y|` in the trace class.
- `ContinuousLinearMap.TraceClass.norm_rankOne` : its trace norm is `‖x‖ ‖y‖`.
- `ContinuousLinearMap.TraceClass.dense_span_rankOne` : the rank-one operators span a dense
  subspace.

## iii. Table of contents

- A. Rank-one operators
- B. Density of the rank-one operators

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Rank-one operators -/

/-- The rank-one operator `|x⟩⟨y|` as a trace-class operator. -/
noncomputable def rankOne (x y : H) : TraceClass H :=
  ofOperator _ (hasRankOneSum_rankOne x y).isTraceClass

@[simp] lemma toOperator_rankOne (x y : H) :
    toOperator (rankOne x y) = InnerProductSpace.rankOne ℂ x y := rfl

variable [CompleteSpace H]

/-- The trace of `A |x⟩⟨y|` is the matrix element `⟪y, A x⟫`. -/
@[simp] lemma trace_smul_rankOne (A : H →L[ℂ] H) (x y : H) :
    trace (A • rankOne x y) = ⟪y, A x⟫_ℂ := by
  rw [trace_eq_tsum (T := A • rankOne x y) ((hasRankOneSum_rankOne x y).mul_left A)]
  simp

/-- The trace norm of `|x⟩⟨y|` is the product of the norms. -/
@[simp] lemma norm_rankOne (x y : H) : ‖rankOne x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm (norm_le_of_forall (by positivity) ?_) ?_
  · intro A
    rw [trace_smul_rankOne]
    calc ‖⟪y, A x⟫_ℂ‖ ≤ ‖y‖ * ‖A x‖ := norm_inner_le_norm y (A x)
      _ ≤ ‖y‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
      _ = ‖x‖ * ‖y‖ * ‖A‖ := by ring
  · simpa only [toOperator_rankOne, InnerProductSpace.norm_rankOne] using
      norm_toOperator_le (rankOne x y)

/-- The rank-one operator `|x⟩⟨y|`, linear in `x` and conjugate-linear in `y`. -/
noncomputable def rankOneL : H →L[ℂ] H →L⋆[ℂ] TraceClass H :=
  (LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) rankOne
    (by intro _ _ _; apply toOperator_injective; simp)
    (by intro _ _ _; apply toOperator_injective; simp)
    (by intro _ _ _; apply toOperator_injective; simp)
    (by intro _ _ _; apply toOperator_injective; simp)).mkContinuous₂ 1 (by
      intro x y
      rw [one_mul, LinearMap.mk₂'ₛₗ_apply, norm_rankOne])

@[simp] lemma rankOneL_apply (x y : H) : rankOneL x y = rankOne x y := rfl

/-! ## B. Density of the rank-one operators -/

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
    Dense (Submodule.span ℂ (Set.range fun p : H × H ↦ rankOne p.1 p.2) : Set (TraceClass H)) := by
  intro T
  obtain ⟨x, y, h⟩ := T.isTraceClass
  refine mem_closure_of_tendsto (hasSum_rankOne h) (.of_forall ?_)
  intro s
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨(x k, y k), rfl⟩

end ContinuousLinearMap.TraceClass
