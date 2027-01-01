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

A bounded operator `A` defines the functional `T ↦ tr (A T)` on the trace class. The norm of this
functional is the norm of `A`. Every bounded functional on the trace class has this form for a
unique `A`.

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

open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [TopologicalSpace ι]

/-! ## A. The pairing with bounded operators -/

/-- The functional `T ↦ tr (A T)` of a bounded operator `A`. -/
noncomputable def tracePairing : (H →L[ℂ] H) →L[ℂ] StrongDual ℂ (TraceClass H) :=
  (⟨traceFunctional, norm_traceFunctional⟩ : TraceClass H →ₗᵢ[ℂ] _).toContinuousLinearMap.flip

@[simp]
lemma tracePairing_apply (A : H →L[ℂ] H) (T : TraceClass H) :
    tracePairing A T = trace (A • T) := rfl

/-- The norm of the functional of `A` is the norm of `A`. -/
lemma norm_tracePairing (A : H →L[ℂ] H) : ‖tracePairing A‖ = ‖A‖ := by
  refine le_antisymm ((tracePairing A).opNorm_le_bound (norm_nonneg A) ?_)
    (A.opNorm_le_of_re_inner_le (norm_nonneg _) ?_)
  · simpa [mul_comm] using norm_trace_smul_le_norm A
  · intro x y hx hy
    rw [inner_re_symm]
    simpa [hx, hy] using (RCLike.re_le_norm _).trans ((tracePairing A).le_opNorm (rankOne x y))

/-- If the matrix elements of bounded operators `A t` are continuous in `t` and the operators have a
common bound then the traces `tr (A t T)` are continuous in `t`. -/
lemma continuous_trace_smul {A : ι → H →L[ℂ] H} {C : NNReal}
    (hC : ∀ t, ‖A t‖ ≤ C) (hA : ∀ x y : H, Continuous fun t ↦ ⟪y, A t x⟫_ℂ) (T : TraceClass H) :
    Continuous fun t ↦ trace (A t • T) := by
  have hspan : ∀ S ∈ Submodule.span ℂ (Set.range (Function.uncurry (rankOne (H := H)))),
      Continuous fun t ↦ tracePairing (A t) S := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨x, y⟩, rfl⟩ := h
      simpa using hA x y
    | zero => simpa using continuous_const
    | add _ _ _ _ h₁ h₂ =>
      simp only [map_add]
      exact h₁.add h₂
    | smul c _ _ h =>
      simp only [map_smul]
      exact h.const_smul c
  exact (continuous_prod_of_dense_continuous_lipschitzWith
    (fun p : TraceClass H × ι ↦ tracePairing (A p.2) p.1) C dense_span_rankOne hspan
    fun t ↦ (tracePairing (A t)).lipschitzWith_of_opNorm_le
      ((norm_tracePairing _).trans_le (hC t))).comp (.prodMk_right T)

/-! ## B. The predual -/

/-- Every functional on the trace class is the functional of a bounded operator. -/
lemma tracePairing_surjective : Function.Surjective (tracePairing (H := H)) := by
  intro φ
  let B := (compL ℂ H (TraceClass H) ℂ φ).comp rankOneL.flip
  refine ⟨(InnerProductSpace.continuousLinearMapOfBilin B).adjoint, ext_on dense_span_rankOne ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  simp [B, adjoint_inner_right]

/-- The bounded operators are the dual of the trace class. -/
noncomputable def predualEquiv : (H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClass H) :=
  .ofSurjective ⟨tracePairing.toLinearMap, norm_tracePairing⟩ tracePairing_surjective

@[simp]
lemma predualEquiv_apply (A : H →L[ℂ] H) : predualEquiv A = tracePairing A := rfl

/-- The operator `A` of a functional `φ` on the trace class satisfies `tr (A T) = φ T`. -/
@[simp]
lemma trace_predualEquiv_symm_smul (φ : StrongDual ℂ (TraceClass H)) (T : TraceClass H) :
    trace (predualEquiv.symm φ • T) = φ T :=
  DFunLike.congr_fun (predualEquiv.apply_symm_apply φ) T

/-- The operator of a functional `φ` on the trace class has the matrix elements
`⟪y, A x⟫ = φ |x⟩⟨y|`. -/
@[simp]
lemma inner_predualEquiv_symm (φ : StrongDual ℂ (TraceClass H)) (x y : H) :
    ⟪y, predualEquiv.symm φ x⟫_ℂ = φ (rankOne x y) := by
  rw [← trace_smul_rankOne, trace_predualEquiv_symm_smul]

/-- The operator of a functional is positive if the functional is positive on all `|x⟩⟨x|`. -/
lemma predualEquiv_symm_nonneg {φ : StrongDual ℂ (TraceClass H)}
    (h : ∀ x, 0 ≤ φ (rankOne x x)) : 0 ≤ predualEquiv.symm φ :=
  nonneg_iff_trace_smul_rankOne_nonneg.mpr fun x ↦ by
    simpa only [trace_predualEquiv_symm_smul] using h x

end ContinuousLinearMap.TraceClass
