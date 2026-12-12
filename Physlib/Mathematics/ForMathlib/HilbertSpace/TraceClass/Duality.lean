/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.RankOne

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

- `ContinuousLinearMap.TraceClass.tracePairing` : the functional `T ↦ tr (A T)` of `A`.
- `ContinuousLinearMap.TraceClass.predualEquiv` : the bounded operators are the dual of the trace
  class.

## iii. Table of contents

- A. The pairing with bounded operators
- B. The predual

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The pairing with bounded operators -/

/-- The functional `T ↦ tr (A T)` of a bounded operator `A`. -/
noncomputable def tracePairing : (H →L[ℂ] H) →L[ℂ] StrongDual ℂ (TraceClass H) :=
  traceFunctionalₗᵢ.toContinuousLinearMap.flip

@[simp] lemma tracePairing_apply (A : H →L[ℂ] H) (T : TraceClass H) :
    tracePairing A T = trace (A • T) := rfl

/-- The pairing with `|x⟩⟨y|` is the matrix element `⟪y, A x⟫`. -/
lemma tracePairing_rankOne (A : H →L[ℂ] H) (x y : H) : tracePairing A (rankOne x y) = ⟪y, A x⟫_ℂ :=
  trace_smul_rankOne A x y

/-- The norm of the functional of `A` is the norm of `A`. -/
lemma norm_tracePairing (A : H →L[ℂ] H) : ‖tracePairing A‖ = ‖A‖ := by
  refine le_antisymm ((tracePairing A).opNorm_le_bound (norm_nonneg A) ?_)
    (A.opNorm_le_of_re_inner_le (norm_nonneg _) ?_)
  · simpa only [tracePairing_apply, mul_comm] using norm_trace_smul_le_norm A
  · intro x y hx hy
    rw [← inner_conj_symm, RCLike.conj_re, ← tracePairing_rankOne]
    refine (RCLike.re_le_norm _).trans (((tracePairing A).le_opNorm _).trans_eq ?_)
    rw [norm_rankOne, hx, hy, one_mul, mul_one]

/-! ## B. The predual -/

/-- Every functional on the trace class is the functional of a bounded operator. -/
lemma tracePairing_surjective : Function.Surjective (tracePairing (H := H)) := by
  intro φ
  let B := (compL ℂ H (TraceClass H) ℂ φ).comp rankOneL.flip
  refine ⟨(InnerProductSpace.continuousLinearMapOfBilin B).adjoint, ext_on dense_span_rankOne ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [tracePairing_rankOne, adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- The bounded operators are the dual of the trace class. -/
noncomputable def predualEquiv : (H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClass H) :=
  .ofSurjective ⟨tracePairing.toLinearMap, norm_tracePairing⟩ tracePairing_surjective

@[simp] lemma predualEquiv_apply (A : H →L[ℂ] H) : predualEquiv A = tracePairing A := rfl

end ContinuousLinearMap.TraceClass
