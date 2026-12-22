/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Duality
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.RankOne
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Normal states

The states of density operators are normal.

## i. Overview

In quantum mechanics a mixed state is a density operator `ρ`. The expectation value of an
observable `A` in it is `tr (ρ A)`. A state of the observables is normal when the expectation
values of increasing observables increase to the expectation value of their supremum.

If observables `Aₙ` increase to `B`, then `tr (Aₙ T)` tends to `tr (B T)` for every trace-class
operator `T`. So the states of density operators are normal.

## ii. Key results

- `QuantumMechanics.tendsto_trace_smul_of_isLUB` : the traces of increasing observables with a
  trace-class operator tend to the trace of their supremum.
- `QuantumMechanics.DensityOperator.isNormal_toState` : the state of a density operator is normal.

## iii. Table of contents

- A. Increasing observables
- B. The states of density operators are normal

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open Filter Topology ProbabilisticTheory ContinuousLinearMap TraceClass
open scoped ComplexOrder

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Increasing observables -/

section Increasing

variable {A : ℕ → (quantum H).Observables} {B : (quantum H).Observables}

/-- The traces `tr (Aₙ T)` of increasing observables that are bounded above converge. -/
lemma exists_tendsto_trace_smul_of_monotone (hA : Monotone A) (hB : ∀ n, A n ≤ B)
    (T : TraceClass H) :
    ∃ z, Tendsto (fun n ↦ trace ((A n : 𝓑(H)) • T)) atTop (𝓝 z) := by
  have hT : T ∈ Submodule.span ℂ (Set.range ((↑) : DensityOperator H → TraceClass H)) :=
    DensityOperator.span_eq_top (H := H) ▸ Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨ρ, rfl⟩ := h
    have hρ := (OrderHomClass.mono (DensityOperator.toState ρ)).comp hA
    refine ⟨_, ((Complex.continuous_ofReal.tendsto _).comp (tendsto_atTop_ciSup hρ
      ⟨DensityOperator.toState ρ B, ?_⟩)).congr ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact OrderHomClass.mono (DensityOperator.toState ρ) (hB n)
    · intro n
      exact DensityOperator.coe_toState_apply ρ (A n)
  | zero => exact ⟨0, by simp⟩
  | add S T _ _ hS hT =>
    obtain ⟨y, hy⟩ := hS
    obtain ⟨z, hz⟩ := hT
    exact ⟨y + z, by simpa using hy.add hz⟩
  | smul c T _ hT =>
    obtain ⟨z, hz⟩ := hT
    exact ⟨c * z, by simpa [smul_comm _ c] using hz.const_mul c⟩

/-- Increasing observables that are bounded above have a bounded operator `C` as the limit of
their traces with trace-class operators. -/
lemma exists_tendsto_trace_smul_forall_of_monotone (hA : Monotone A) (hB : ∀ n, A n ≤ B) :
    ∃ C : 𝓑(H), ∀ T : TraceClass H,
      Tendsto (fun n ↦ trace ((A n : 𝓑(H)) • T)) atTop (𝓝 (trace (C • T))) := by
  choose f hf using exists_tendsto_trace_smul_of_monotone hA hB
  obtain ⟨C, hC⟩ := tracePairing_surjective (continuousLinearMapOfTendsto
    (fun n ↦ tracePairing (A n : 𝓑(H))) (tendsto_pi_nhds.mpr hf))
  refine ⟨C, ?_⟩
  intro T
  rw [← tracePairing_apply, hC]
  exact hf T

/-- If observables `Aₙ` increase to `B`, then `tr (Aₙ T)` tends to `tr (B T)` for every
trace-class operator `T`. -/
lemma tendsto_trace_smul_of_isLUB (hA : Monotone A) (hB : IsLUB (Set.range A) B)
    (T : TraceClass H) : Tendsto (fun n ↦ trace ((A n : 𝓑(H)) • T)) atTop
      (𝓝 (trace ((B : 𝓑(H)) • T))) := by
  have hub (n : ℕ) : A n ≤ B := hB.1 ⟨n, rfl⟩
  obtain ⟨C, hC⟩ := exists_tendsto_trace_smul_forall_of_monotone hA hub
  have hlow (m : ℕ) : (A m : 𝓑(H)) ≤ C := by
    refine sub_nonneg.mp (nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_)
    intro x
    have h := (hC (TraceClass.rankOne x x)).sub_const
      (trace ((A m : 𝓑(H)) • TraceClass.rankOne x x))
    simp only [← map_sub, ← sub_smul] at h
    refine ge_of_tendsto h ((eventually_ge_atTop m).mono ?_)
    intro n hn
    exact nonneg_iff_trace_smul_rankOne_nonneg.mp (sub_nonneg.mpr (hA hn)) x
  have hup : C ≤ (B : 𝓑(H)) := by
    refine sub_nonneg.mp (nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_)
    intro x
    have h := (hC (TraceClass.rankOne x x)).const_sub
      (trace ((B : 𝓑(H)) • TraceClass.rankOne x x))
    simp only [← map_sub, ← sub_smul] at h
    refine ge_of_tendsto' h ?_
    intro n
    exact nonneg_iff_trace_smul_rankOne_nonneg.mp (sub_nonneg.mpr (hub n)) x
  have hCsa : IsSelfAdjoint C := by
    simpa using (sub_nonneg.mpr (hlow 0)).isSelfAdjoint.add (A 0).2
  have hC' : (⟨C, hCsa⟩ : (quantum H).Observables) ∈ upperBounds (Set.range A) := by
    rintro _ ⟨n, rfl⟩
    exact hlow n
  rw [le_antisymm (hB.2 hC') hup]
  exact hC T

end Increasing

/-! ## B. The states of density operators are normal -/

/-- The state of a density operator is normal. -/
lemma DensityOperator.isNormal_toState (ρ : DensityOperator H) : ρ.toState.IsNormal := by
  intro A B hA hB
  refine isLUB_of_tendsto_atTop ((OrderHomClass.mono ρ.toState).comp hA) ?_
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_trace_smul_of_isLUB hA hB ρ.1)
  simpa [Function.comp_def, ← DensityOperator.coe_toState_apply] using h

end QuantumMechanics
