/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Duality

/-!
# Suprema of increasing families of operators

The trace pairing with a trace-class operator preserves suprema of increasing families.

## i. Overview

Let a directed family of self-adjoint operators `A` increase to its supremum `B`. Then `tr (A T)`
tends to `tr (B T)` for every trace-class operator `T`.

## ii. Key results

- `ContinuousLinearMap.TraceClass.nonneg_of_tendsto_trace_smul` : a limit of positive operators is
  positive.
- `ContinuousLinearMap.TraceClass.tendsto_trace_smul_of_isLUB` : the trace pairing preserves
  suprema of increasing families.

## iii. Table of contents

- A. Limits of positive operators
- B. Increasing families of operators

## iv. References

* None.

-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Limits of positive operators -/

/-- If the traces `tr (Aᵢ T)` of positive operators `Aᵢ` tend to `tr (C T)` for every trace-class
operator `T`, then `C` is positive. -/
lemma nonneg_of_tendsto_trace_smul {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → H →L[ℂ] H}
    {C : H →L[ℂ] H}
    (hC : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (A i • T)) l (𝓝 (trace (C • T))))
    (hA : ∀ᶠ i in l, 0 ≤ A i) : 0 ≤ C := by
  refine nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_
  intro x
  exact ge_of_tendsto (hC _) (hA.mono fun i hi ↦ nonneg_iff_trace_smul_rankOne_nonneg.mp hi x)

/-! ## B. Increasing families of operators -/

/-- The traces `tr (A T)` with a positive operator `T` increase with `A`. -/
lemma re_trace_smul_le_re_trace_smul {A B : selfAdjoint (H →L[ℂ] H)} (h : A ≤ B)
    {T : TraceClass H} (hT : 0 ≤ toOperator T) :
    (trace ((A : H →L[ℂ] H) • T)).re ≤ (trace ((B : H →L[ℂ] H) • T)).re := by
  have hle := trace_smul_nonneg (A := (B : H →L[ℂ] H) - (A : H →L[ℂ] H)) (sub_nonneg.mpr h) hT
  rw [sub_smul, map_sub, sub_nonneg] at hle
  exact (Complex.le_def.mp hle).1

variable {d : Set (selfAdjoint (H →L[ℂ] H))} {B : selfAdjoint (H →L[ℂ] H)}

/-- The traces `tr (A T)` of an increasing family of operators that is bounded above converge. -/
lemma exists_tendsto_trace_smul_of_bddAbove (hd : BddAbove d) (T : TraceClass H) :
    ∃ z, Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) atTop (𝓝 z) := by
  obtain ⟨B, hB⟩ := hd
  have hT : T ∈ Submodule.span ℂ {T : TraceClass H | 0 ≤ toOperator T} :=
    span_nonneg (H := H) ▸ Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem T hT =>
    refine ⟨_, ((Complex.continuous_ofReal.tendsto _).comp (tendsto_atTop_ciSup
      (f := fun A : d ↦ (trace ((A : H →L[ℂ] H) • T)).re)
      (fun _ _ h ↦ re_trace_smul_le_re_trace_smul h hT)
      ⟨_, Set.forall_mem_range.mpr fun A ↦ re_trace_smul_le_re_trace_smul (hB A.2) hT⟩)).congr ?_⟩
    intro A
    exact ofReal_re_trace_smul A.1.2
      (toOperator_injective (IsSelfAdjoint.of_nonneg hT).star_eq)
  | zero => exact ⟨0, by simpa using tendsto_const_nhds⟩
  | add S T _ _ hS hT =>
    obtain ⟨y, hy⟩ := hS
    obtain ⟨z, hz⟩ := hT
    exact ⟨y + z, by simpa using hy.add hz⟩
  | smul c T _ hT =>
    obtain ⟨z, hz⟩ := hT
    exact ⟨c * z, by simpa [smul_comm _ c] using hz.const_mul c⟩

/-- An increasing family of operators that is bounded above converges to a bounded operator `C` in
the traces with trace-class operators. -/
lemma exists_tendsto_trace_smul_forall_of_bddAbove (hd : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) (hB : BddAbove d) : ∃ C : H →L[ℂ] H, ∀ T : TraceClass H,
      Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) atTop (𝓝 (trace (C • T))) := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  choose f hf using exists_tendsto_trace_smul_of_bddAbove hB
  obtain ⟨A₀, hA₀⟩ := hd
  obtain ⟨B, hB⟩ := hB
  have hbound (T : TraceClass H) :
      ‖f T‖ ≤ max ‖(A₀ : H →L[ℂ] H)‖ ‖(B : H →L[ℂ] H)‖ * ‖T‖ := by
    refine le_of_tendsto (hf T).norm ((eventually_ge_atTop ⟨A₀, hA₀⟩).mono ?_)
    intro A hA
    refine (norm_trace_smul_le_norm _ T).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (A.1.2.norm_le_max_of_le_of_le hA (hB A.2)) (norm_nonneg T)
  obtain ⟨C, hC⟩ := tracePairing_surjective ((linearMapOfTendsto f
    (fun A : d ↦ (tracePairing (A : H →L[ℂ] H)).toLinearMap) (tendsto_pi_nhds.mpr hf)).mkContinuous
      _ hbound)
  refine ⟨C, ?_⟩
  intro T
  rw [← tracePairing_apply, hC]
  exact hf T

/-- If an increasing family of operators `A` has the supremum `B`, then `tr (A T)` tends to
`tr (B T)` for every trace-class operator `T`. -/
lemma tendsto_trace_smul_of_isLUB (hd : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d)
    (hB : IsLUB d B) (T : TraceClass H) :
    Tendsto (fun A : d ↦ trace ((A : H →L[ℂ] H) • T)) atTop (𝓝 (trace ((B : H →L[ℂ] H) • T))) := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  obtain ⟨C, hC⟩ := exists_tendsto_trace_smul_forall_of_bddAbove hd hdir hB.bddAbove
  have hlow (A : d) : (A : H →L[ℂ] H) ≤ C := sub_nonneg.mp <| nonneg_of_tendsto_trace_smul
    (A := fun A' : d ↦ (A' : H →L[ℂ] H) - (A.1 : H →L[ℂ] H))
    (by simpa [sub_smul] using fun T ↦ (hC T).sub_const (trace ((A.1 : H →L[ℂ] H) • T)))
    ((eventually_ge_atTop A).mono fun _ h ↦ sub_nonneg.mpr h)
  have hup : C ≤ (B : H →L[ℂ] H) := sub_nonneg.mp <| nonneg_of_tendsto_trace_smul
    (A := fun A : d ↦ (B : H →L[ℂ] H) - (A.1 : H →L[ℂ] H))
    (by simpa [sub_smul] using fun T ↦ (hC T).const_sub (trace ((B : H →L[ℂ] H) • T)))
    (.of_forall fun A ↦ sub_nonneg.mpr (hB.1 A.2))
  obtain ⟨A₀⟩ := ‹Nonempty d›
  have hCsa : IsSelfAdjoint C := by
    simpa using (sub_nonneg.mpr (hlow A₀)).isSelfAdjoint.add A₀.1.2
  have hC' : (⟨C, hCsa⟩ : selfAdjoint (H →L[ℂ] H)) ∈ upperBounds d := by
    intro A hA
    exact hlow ⟨A, hA⟩
  rw [le_antisymm (hB.2 hC') hup]
  exact hC T

end ContinuousLinearMap.TraceClass
