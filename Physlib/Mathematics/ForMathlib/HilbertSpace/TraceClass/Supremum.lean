/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Duality

/-!
# Suprema of increasing families of operators

The traces with a trace-class operator preserve suprema of increasing families of operators.

## i. Overview

If a directed family of self-adjoint operators `A` increases to its supremum `B`, then `tr (A T)`
tends to `tr (B T)` for every trace-class operator `T`.

By the Banach–Alaoglu theorem a bounded family of operators `A` has a limit point `C` for which
`tr (A T)` approaches `tr (C T)` for every trace-class operator `T`. For an increasing family
every such limit point is the supremum.

## ii. Key results

- `ContinuousLinearMap.TraceClass.le_of_tendsto_trace_smul` : limits of the traces `tr (A T)` for
  every trace-class operator `T` preserve the order of the operators `A`.
- `ContinuousLinearMap.TraceClass.tendsto_trace_smul_of_isLUB` : the traces with a trace-class
  operator preserve suprema of increasing families of operators.

## iii. Table of contents

- A. Limits preserve the order
- B. Increasing families converge to their supremum

## iv. References

* None.

-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Limits preserve the order -/

/-- If `tr (Aᵢ T)` tends to `tr (C T)` and `tr (Bᵢ T)` tends to `tr (D T)` for every trace-class
operator `T`, then `Aᵢ ≤ Bᵢ` implies `C ≤ D`. -/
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

/-! ## B. Increasing families converge to their supremum -/

variable {d : Set (selfAdjoint (H →L[ℂ] H))} {B : selfAdjoint (H →L[ℂ] H)}

/-- The functional `T ↦ tr (A T)` of an operator `A` with `A₀ ≤ A ≤ B` has norm at most the larger
of the norms of `A₀` and `B`. -/
lemma tracePairing_mem_closedBall {A₀ A : selfAdjoint (H →L[ℂ] H)} (h₀ : A₀ ≤ A) (h : A ≤ B) :
    StrongDual.toWeakDual (tracePairing (A : H →L[ℂ] H)) ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall 0 (max ‖(A₀ : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖) := by
  have h₀' : (A₀ : H →L[ℂ] H) ≤ A := h₀
  have h' : (A : H →L[ℂ] H) ≤ B := h
  simpa [norm_tracePairing] using IsSelfAdjoint.norm_le_max_of_le_of_le h₀' h' A.2

/-- Along an ultrafilter on a family of operators `A` with `A₀ ≤ A ≤ B` the traces `tr (A T)` tend
to `tr (C T)` for an operator `C`. This is the Banach–Alaoglu theorem. -/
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

/-- If `tr (A T)` tends to `tr (C T)` for every trace-class operator `T` along an increasing family
of operators `A`, then `C` is the supremum of the family. -/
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
