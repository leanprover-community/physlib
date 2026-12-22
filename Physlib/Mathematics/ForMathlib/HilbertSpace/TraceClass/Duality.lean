/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.RankOne

/-!
# The trace class as the predual of the bounded operators

The bounded operators are the dual of the trace class.

## i. Overview

A bounded operator `A` defines the functional `T ↦ tr (A T)` on the trace class. The norm of this
functional is the norm of `A`. Every bounded functional on the trace class has this form for a
unique `A`.

If a directed family of self-adjoint operators `A` increases to its supremum `B`, then `tr (A T)`
tends to `tr (B T)` for every trace-class operator `T`.

## ii. Key results

- `ContinuousLinearMap.TraceClass.tracePairing` : the functional `T ↦ tr (A T)` of `A`.
- `ContinuousLinearMap.TraceClass.predualEquiv` : the bounded operators are the dual of the trace
  class.
- `ContinuousLinearMap.TraceClass.tendsto_trace_smul_of_isLUB` : the traces with a trace-class
  operator preserve suprema of increasing families of operators.

## iii. Table of contents

- A. The pairing with bounded operators
- B. The predual
- C. Increasing families of operators

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

/-! ## C. Increasing families of operators -/

/-- Limits in the traces with trace-class operators preserve the order of operators. -/
lemma le_of_tendsto_trace_smul {ι : Type*} {l : Filter ι} [l.NeBot] {A B : ι → H →L[ℂ] H}
    {C D : H →L[ℂ] H}
    (hA : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (A i • T)) l (𝓝 (trace (C • T))))
    (hB : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (B i • T)) l (𝓝 (trace (D • T))))
    (h : ∀ᶠ i in l, A i ≤ B i) : C ≤ D := by
  refine sub_nonneg.mp (nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_)
  intro x
  rw [sub_smul, map_sub]
  refine ge_of_tendsto ((hB _).sub (hA _)) (h.mono ?_)
  intro i hi
  rw [← map_sub, ← sub_smul]
  exact nonneg_iff_trace_smul_rankOne_nonneg.mp (sub_nonneg.mpr hi) x

variable {d : Set (selfAdjoint (H →L[ℂ] H))} {B : selfAdjoint (H →L[ℂ] H)}

/-- The functional of an operator between `A₀` and `B` has norm at most the larger of their
norms. -/
lemma tracePairing_mem_closedBall {A₀ A : selfAdjoint (H →L[ℂ] H)} (h₀ : A₀ ≤ A) (h : A ≤ B) :
    StrongDual.toWeakDual (tracePairing (A : H →L[ℂ] H)) ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall 0 (max ‖(A₀ : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖) := by
  have h₀' : (A₀ : H →L[ℂ] H) ≤ A := h₀
  have h' : (A : H →L[ℂ] H) ≤ B := h
  simpa [norm_tracePairing] using IsSelfAdjoint.norm_le_max_of_le_of_le h₀' h' A.2

/-- A family of operators between `A₀` and `B` converges along every ultrafilter in the traces with
trace-class operators. This is the Banach–Alaoglu theorem. -/
lemma exists_tendsto_trace_smul {U : Ultrafilter d} {A₀ : d} (hU : ∀ᶠ A in U, A₀ ≤ A)
    (hB : B ∈ upperBounds d) : ∃ C : H →L[ℂ] H, ∀ T : TraceClass H,
      Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) U (𝓝 (trace (C • T))) := by
  obtain ⟨φ, -, hφ⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℂ) 0 _).ultrafilter_le_nhds
    (U.map fun A : d ↦ StrongDual.toWeakDual (tracePairing (A : H →L[ℂ] H)))
    (le_principal_iff.mpr (hU.mono fun A hA ↦ tracePairing_mem_closedBall hA (hB A.2)))
  obtain ⟨C, rfl⟩ := tracePairing_surjective (WeakDual.toStrongDual φ)
  have hφ' : Tendsto (fun A : d ↦ StrongDual.toWeakDual (tracePairing (A : H →L[ℂ] H))) U
    (𝓝 (StrongDual.toWeakDual (tracePairing C))) := hφ
  exact ⟨C, fun T ↦ ((WeakDual.continuous_eval continuous_id T).tendsto _).comp hφ'⟩

/-- A limit of an increasing family of operators in the traces with trace-class operators is the
supremum of the family. -/
lemma eq_of_tendsto_trace_smul (hB : IsLUB d B) {l : Filter d} [l.NeBot] (hl : l ≤ atTop)
    {C : H →L[ℂ] H}
    (hC : ∀ T : TraceClass H, Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) l
      (𝓝 (trace (C • T)))) : C = B := by
  have hup : C ≤ B := le_of_tendsto_trace_smul hC (fun _ ↦ tendsto_const_nhds)
    (.of_forall fun A ↦ hB.1 A.2)
  have hCsa : IsSelfAdjoint C := by
    simpa using (sub_nonneg.mpr hup).isSelfAdjoint.neg.add B.2
  have hC' : (⟨C, hCsa⟩ : selfAdjoint (H →L[ℂ] H)) ∈ upperBounds d := by
    intro A hA
    exact le_of_tendsto_trace_smul (B := fun A : d ↦ (A : H →L[ℂ] H)) (fun _ ↦ tendsto_const_nhds)
      hC (hl (eventually_ge_atTop (⟨A, hA⟩ : d)))
  exact le_antisymm hup (hB.2 hC')

/-- If a directed family of self-adjoint operators `A` increases to its supremum `B`, then
`tr (A T)` tends to `tr (B T)` for every trace-class operator `T`. -/
lemma tendsto_trace_smul_of_isLUB (hd : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d)
    (hB : IsLUB d B) (T : TraceClass H) :
    Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) atTop
      (𝓝 (trace ((B : H →L[ℂ] H) • T))) := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  obtain ⟨A₀⟩ := ‹Nonempty d›
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro U hU
  obtain ⟨C, hC⟩ := exists_tendsto_trace_smul (hU (eventually_ge_atTop A₀)) hB.1
  rw [← eq_of_tendsto_trace_smul hB hU hC]
  exact hC T

end ContinuousLinearMap.TraceClass
