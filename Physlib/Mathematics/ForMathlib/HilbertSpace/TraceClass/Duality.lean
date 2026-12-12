/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Complete

/-!
# The trace class as the predual of the bounded operators

The bounded operators are the dual of the trace class.

## i. Overview

A bounded operator `A` defines the functional `T ↦ tr (A T)` on the trace class. Its value on the
rank-one operator `|x⟩⟨y|` is the matrix element `⟪y, A x⟫`, so the norm of the functional is the
norm of `A`. Conversely the values of a functional on rank-one operators form a bounded
sesquilinear form on the Hilbert space. The operator of this form represents the functional,
since the rank-one operators span a dense subspace of the trace class.

## ii. Key results

- `ContinuousLinearMap.TraceClass.ketBra` : the rank-one operator `|x⟩⟨y|` in the trace class.
- `ContinuousLinearMap.TraceClass.dense_span_ketBra` : rank-one operators span a dense subspace.
- `ContinuousLinearMap.TraceClass.tracePairing` : the functional `T ↦ tr (A T)` of `A`.
- `ContinuousLinearMap.TraceClass.predualEquiv` : the bounded operators are the dual of the trace
  class.

## iii. Table of contents

- A. Rank-one operators
- B. The pairing with bounded operators
- C. The predual

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Rank-one operators -/

/-- The trace of `A |x⟩⟨y|` is the matrix element `⟪y, A x⟫`. -/
lemma trace_smul_rankOne (A : H →L[ℂ] H) (x y : H) :
    trace (A • ofOperator _ (hasRankOneSum_rankOne x y).isTraceClass) = ⟪y, A x⟫_ℂ := by
  rw [trace_eq_tsum (T := A • ofOperator _ _) ((hasRankOneSum_rankOne x y).mul_left A)]
  simp

/-- The trace of `A |x⟩⟨y|` is at most `‖x‖ ‖y‖ ‖A‖`. -/
lemma norm_trace_smul_rankOne_le (A : H →L[ℂ] H) (x y : H) :
    ‖trace (A • ofOperator _ (hasRankOneSum_rankOne x y).isTraceClass)‖ ≤ ‖x‖ * ‖y‖ * ‖A‖ := by
  rw [trace_smul_rankOne]
  calc ‖⟪y, A x⟫_ℂ‖ ≤ ‖y‖ * ‖A x‖ := norm_inner_le_norm y (A x)
    _ ≤ ‖y‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖x‖ * ‖y‖ * ‖A‖ := by ring

/-- The rank-one operator `|x⟩⟨y|`, linear in `x` and conjugate-linear in `y`. -/
noncomputable def ketBra : H →L[ℂ] H →L⋆[ℂ] TraceClass H :=
  (LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun x y ↦ ofOperator _ (hasRankOneSum_rankOne x y).isTraceClass)
    (by intro _ _ _; apply toOperator_injective; simp)
    (by intro _ _ _; apply toOperator_injective; simp)
    (by intro _ _ _; apply toOperator_injective; simp)
    (by intro _ _ _; apply toOperator_injective; simp)).mkContinuous₂ 1 (by
      intro x y
      refine norm_le_of_forall (by positivity) ?_
      intro A
      rw [one_mul, LinearMap.mk₂'ₛₗ_apply]
      exact norm_trace_smul_rankOne_le A x y)

@[simp] lemma toOperator_ketBra (x y : H) : toOperator (ketBra x y) = rankOne ℂ x y := rfl

/-- The trace norm of `|x⟩⟨y|` is the product of the norms. -/
@[simp] lemma norm_ketBra (x y : H) : ‖ketBra x y‖ = ‖x‖ * ‖y‖ := by
  refine le_antisymm (norm_le_of_forall (by positivity) ?_) ?_
  · intro A
    exact norm_trace_smul_rankOne_le A x y
  · simpa only [toOperator_ketBra, norm_rankOne] using norm_toOperator_le (ketBra x y)

/-- A sum of rank-one operators converges in the trace norm. -/
lemma hasSum_ketBra {x y : κ → H} {T : TraceClass H} (h : HasRankOneSum x y (toOperator T)) :
    HasSum (fun k ↦ ketBra (x k) (y k)) T := by
  have hs : Summable fun k ↦ ketBra (x k) (y k) := by
    refine .of_norm_bounded (h.left.add h.right) ?_
    intro k
    rw [norm_ketBra]
    nlinarith [sq_nonneg (‖x k‖ - ‖y k‖)]
  refine hs.hasSum_iff.mpr (toOperator_injective ?_)
  exact (hs.hasSum.mapL toOperatorL).unique h.hasSum

/-- The rank-one operators span a dense subspace of the trace class. -/
lemma dense_span_ketBra :
    Dense (Submodule.span ℂ (Set.range fun p : H × H ↦ ketBra p.1 p.2) : Set (TraceClass H)) := by
  intro T
  obtain ⟨x, y, h⟩ := T.isTraceClass
  refine mem_closure_of_tendsto (hasSum_ketBra h) (.of_forall ?_)
  intro s
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨(x k, y k), rfl⟩

/-! ## B. The pairing with bounded operators -/

/-- The functional `T ↦ tr (A T)` of a bounded operator `A`. -/
noncomputable def tracePairing : (H →L[ℂ] H) →L[ℂ] StrongDual ℂ (TraceClass H) :=
  traceFunctionalₗᵢ.toContinuousLinearMap.flip

@[simp] lemma tracePairing_apply (A : H →L[ℂ] H) (T : TraceClass H) :
    tracePairing A T = trace (A • T) := rfl

/-- The pairing with `|x⟩⟨y|` is the matrix element `⟪y, A x⟫`. -/
lemma tracePairing_ketBra (A : H →L[ℂ] H) (x y : H) : tracePairing A (ketBra x y) = ⟪y, A x⟫_ℂ :=
  trace_smul_rankOne A x y

/-- The norm of the functional of `A` is the norm of `A`. -/
lemma norm_tracePairing (A : H →L[ℂ] H) : ‖tracePairing A‖ = ‖A‖ := by
  refine le_antisymm ((tracePairing A).opNorm_le_bound (norm_nonneg A) ?_)
    (A.opNorm_le_of_re_inner_le (norm_nonneg _) ?_)
  · simpa only [tracePairing_apply, mul_comm] using norm_trace_smul_le_norm A
  · intro x y hx hy
    rw [← inner_conj_symm, RCLike.conj_re, ← tracePairing_ketBra]
    refine (RCLike.re_le_norm _).trans (((tracePairing A).le_opNorm _).trans_eq ?_)
    rw [norm_ketBra, hx, hy, one_mul, mul_one]

/-! ## C. The predual -/

/-- Every functional on the trace class is the functional of a bounded operator. -/
lemma tracePairing_surjective : Function.Surjective (tracePairing (H := H)) := by
  intro φ
  let B := (compL ℂ H (TraceClass H) ℂ φ).comp ketBra.flip
  refine ⟨(continuousLinearMapOfBilin B).adjoint, ext_on dense_span_ketBra ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [tracePairing_ketBra, adjoint_inner_right, continuousLinearMapOfBilin_apply]
  rfl

/-- The bounded operators are the dual of the trace class. -/
noncomputable def predualEquiv : (H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClass H) :=
  .ofSurjective ⟨tracePairing.toLinearMap, norm_tracePairing⟩ tracePairing_surjective

@[simp] lemma predualEquiv_apply (A : H →L[ℂ] H) : predualEquiv A = tracePairing A := rfl

end ContinuousLinearMap.TraceClass
