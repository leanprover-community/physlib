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

/-- If a directed family of self-adjoint operators `A` increases to its supremum `B`, then
`tr (A T)` tends to `tr (B T)` for every trace-class operator `T`. A bounded family of operators
has limit points by the Banach–Alaoglu theorem and every limit point is the supremum. -/
lemma tendsto_trace_smul_of_isLUB {d : Set (selfAdjoint (H →L[ℂ] H))}
    {B : selfAdjoint (H →L[ℂ] H)} (hd : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d)
    (hB : IsLUB d B) (T : TraceClass H) :
    Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) atTop
      (𝓝 (trace ((B : H →L[ℂ] H) • T))) := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  obtain ⟨A₀, hA₀⟩ := hd
  suffices h : Tendsto (fun A : d ↦ StrongDual.toWeakDual (tracePairing (A : H →L[ℂ] H))) atTop
      (𝓝 (StrongDual.toWeakDual (tracePairing (B : H →L[ℂ] H)))) from
    ((WeakDual.continuous_eval continuous_id T).tendsto _).comp h
  refine (WeakDual.isCompact_closedBall (𝕜 := ℂ) (0 : StrongDual ℂ (TraceClass H))
    (max ‖(A₀ : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖)).tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop ⟨A₀, hA₀⟩).mono ?_) ?_
  · intro A hA
    have hA₀A : (A₀ : H →L[ℂ] H) ≤ A.1 := hA
    have hAB : (A.1 : H →L[ℂ] H) ≤ B := hB.1 A.2
    simpa [norm_tracePairing] using IsSelfAdjoint.norm_le_max_of_le_of_le hA₀A hAB A.1.2
  intro φ _ hφ
  obtain ⟨C, hC⟩ := tracePairing_surjective (WeakDual.toStrongDual φ)
  obtain ⟨U, hU, hUφ⟩ := mapClusterPt_iff_ultrafilter.mp hφ
  have hlim (T : TraceClass H) :
      Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) U (𝓝 (trace (C • T))) := by
    rw [← tracePairing_apply C, hC]
    exact ((WeakDual.continuous_eval continuous_id T).tendsto _).comp hUφ
  have hup : C ≤ B := le_of_tendsto_trace_smul hlim (fun _ ↦ tendsto_const_nhds)
    (.of_forall fun A ↦ hB.1 A.2)
  have hCsa : IsSelfAdjoint C := by
    simpa using (sub_nonneg.mpr hup).isSelfAdjoint.neg.add B.2
  have hlow (A : d) : (A : H →L[ℂ] H) ≤ C := le_of_tendsto_trace_smul
    (fun _ ↦ tendsto_const_nhds) hlim (hU (eventually_ge_atTop A))
  have hC' : (⟨C, hCsa⟩ : selfAdjoint (H →L[ℂ] H)) ∈ upperBounds d := by
    intro A hA
    exact hlow ⟨A, hA⟩
  rw [← le_antisymm hup (hB.2 hC')]
  exact (congrArg StrongDual.toWeakDual hC).symm

end ContinuousLinearMap.TraceClass
