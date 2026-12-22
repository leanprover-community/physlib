/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Duality
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.RankOne
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Normal states

The states of density operators are normal.

## i. Overview

In quantum mechanics a mixed state is a density operator `ρ`. The expectation value of an
observable `A` in it is `tr (ρ A)`. A state of the observables is normal in the sense of von
Neumann algebras when the expectation values of every increasing directed family of observables
increase to the expectation value of its supremum. Such a state is normal for increasing
sequences in particular.

If a directed family of observables `A` increases to `B`, then `tr (A T)` tends to `tr (B T)` for
every trace-class operator `T`. So the states of density operators are normal in the sense of von
Neumann algebras.

## ii. Key results

- `QuantumMechanics.tendsto_trace_smul_of_isLUB` : the traces of an increasing directed family of
  observables with a trace-class operator tend to the trace of its supremum.
- `QuantumMechanics.DensityOperator.upperScottContinuous_toState` : the state of a density
  operator preserves suprema of increasing directed families.

## iii. Table of contents

- A. Increasing observables
- B. The states of density operators are normal

## iv. References

* Kadison and Ringrose, Fundamentals of the Theory of Operator Algebras, Vol. II, Theorem 7.1.12.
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

variable {d : Set (quantum H).Observables} {B : (quantum H).Observables}

/-- Operators `Aᵢ` that eventually lie above `D` keep `D` below their limit `C`. The limit is taken
in the traces `tr (Aᵢ T)` with every trace-class operator `T`. -/
lemma le_of_tendsto_trace_smul {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → 𝓑(H)} {C D : 𝓑(H)}
    (hC : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (A i • T)) l (𝓝 (trace (C • T))))
    (hD : ∀ᶠ i in l, D ≤ A i) : D ≤ C := by
  refine sub_nonneg.mp (nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_)
  intro x
  have h := (hC (TraceClass.rankOne x x)).sub_const (trace (D • TraceClass.rankOne x x))
  simp only [← map_sub, ← sub_smul] at h
  exact ge_of_tendsto h (hD.mono fun i hi ↦ nonneg_iff_trace_smul_rankOne_nonneg.mp
    (sub_nonneg.mpr hi) x)

/-- Operators `Aᵢ` that eventually lie below `D` keep their limit `C` below `D`. The limit is taken
in the traces `tr (Aᵢ T)` with every trace-class operator `T`. -/
lemma le_of_tendsto_trace_smul' {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → 𝓑(H)} {C D : 𝓑(H)}
    (hC : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (A i • T)) l (𝓝 (trace (C • T))))
    (hD : ∀ᶠ i in l, A i ≤ D) : C ≤ D := by
  refine sub_nonneg.mp (nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_)
  intro x
  have h := (hC (TraceClass.rankOne x x)).const_sub (trace (D • TraceClass.rankOne x x))
  simp only [← map_sub, ← sub_smul] at h
  exact ge_of_tendsto h (hD.mono fun i hi ↦ nonneg_iff_trace_smul_rankOne_nonneg.mp
    (sub_nonneg.mpr hi) x)

/-- The traces `tr (A T)` of an increasing directed family of observables that is bounded above
converge. -/
lemma exists_tendsto_trace_smul_of_bddAbove (hB : B ∈ upperBounds d) (T : TraceClass H) :
    ∃ z, Tendsto (fun A : d ↦ trace ((A.1 : 𝓑(H)) • T)) atTop (𝓝 z) := by
  have hT : T ∈ Submodule.span ℂ (Set.range ((↑) : DensityOperator H → TraceClass H)) :=
    DensityOperator.span_eq_top (H := H) ▸ Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨ρ, rfl⟩ := h
    have hρ := (OrderHomClass.mono (DensityOperator.toState ρ)).comp (Subtype.val_monotone (· ∈ d))
    refine ⟨_, ((Complex.continuous_ofReal.tendsto _).comp (tendsto_atTop_ciSup hρ
      ⟨DensityOperator.toState ρ B, ?_⟩)).congr ?_⟩
    · rintro _ ⟨A, rfl⟩
      exact OrderHomClass.mono (DensityOperator.toState ρ) (hB A.2)
    · intro A
      exact DensityOperator.coe_toState_apply ρ A.1
  | zero => exact ⟨0, by simpa using tendsto_const_nhds⟩
  | add S T _ _ hS hT =>
    obtain ⟨y, hy⟩ := hS
    obtain ⟨z, hz⟩ := hT
    exact ⟨y + z, by simpa using hy.add hz⟩
  | smul c T _ hT =>
    obtain ⟨z, hz⟩ := hT
    exact ⟨c * z, by simpa [smul_comm _ c] using hz.const_mul c⟩

/-- An increasing directed family of observables that is bounded above has a bounded operator `C`
as the limit of its traces with trace-class operators. -/
lemma exists_tendsto_trace_smul_forall_of_bddAbove (hd : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) (hB : B ∈ upperBounds d) : ∃ C : 𝓑(H), ∀ T : TraceClass H,
      Tendsto (fun A : d ↦ trace ((A.1 : 𝓑(H)) • T)) atTop (𝓝 (trace (C • T))) := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  obtain ⟨A₀, hA₀⟩ := hd
  choose f hf using exists_tendsto_trace_smul_of_bddAbove hB
  have hbound (T : TraceClass H) : ‖f T‖ ≤ max ‖(A₀ : 𝓑(H))‖ ‖(B : 𝓑(H))‖ * ‖T‖ := by
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hf T))
      ((eventually_ge_atTop ⟨A₀, hA₀⟩).mono ?_)
    intro A hA
    refine (norm_trace_smul_le _ T).trans ?_
    rw [← norm_eq_trace_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (A.1.2.norm_le_max_of_le_of_le hA (hB A.2)) (norm_nonneg T)
  obtain ⟨C, hC⟩ := tracePairing_surjective ((linearMapOfTendsto f
    (fun A : d ↦ (tracePairing (A.1 : 𝓑(H))).toLinearMap) (tendsto_pi_nhds.mpr hf)).mkContinuous
      _ hbound)
  refine ⟨C, ?_⟩
  intro T
  rw [← tracePairing_apply, hC]
  exact hf T

/-- If a directed family of observables `A` increases to `B`, then `tr (A T)` tends to `tr (B T)`
for every trace-class operator `T`. -/
lemma tendsto_trace_smul_of_isLUB (hd : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d)
    (hB : IsLUB d B) (T : TraceClass H) : Tendsto (fun A : d ↦ trace ((A.1 : 𝓑(H)) • T)) atTop
      (𝓝 (trace ((B : 𝓑(H)) • T))) := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  obtain ⟨C, hC⟩ := exists_tendsto_trace_smul_forall_of_bddAbove hd hdir hB.1
  have hlow (A : d) : (A.1 : 𝓑(H)) ≤ C :=
    le_of_tendsto_trace_smul hC ((eventually_ge_atTop A).mono fun _ h ↦ h)
  have hup : C ≤ (B : 𝓑(H)) := le_of_tendsto_trace_smul' hC (.of_forall fun A ↦ hB.1 A.2)
  obtain ⟨A₀⟩ := ‹Nonempty d›
  have hCsa : IsSelfAdjoint C := by
    simpa using (sub_nonneg.mpr (hlow A₀)).isSelfAdjoint.add A₀.1.2
  have hC' : (⟨C, hCsa⟩ : (quantum H).Observables) ∈ upperBounds d := by
    intro A hA
    exact hlow ⟨A, hA⟩
  rw [le_antisymm (hB.2 hC') hup]
  exact hC T

end Increasing

/-! ## B. The states of density operators are normal -/

/-- The state of a density operator preserves suprema of increasing directed families. -/
lemma DensityOperator.upperScottContinuous_toState (ρ : DensityOperator H) :
    UpperScottContinuous ρ.toState := by
  intro d hd hdir B hB
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  rw [Set.image_eq_range]
  refine isLUB_of_tendsto_atTop ((OrderHomClass.mono ρ.toState).comp (Subtype.val_monotone _)) ?_
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_trace_smul_of_isLUB hd hdir hB ρ.1)
  simpa [Function.comp_def, ← DensityOperator.coe_toState_apply] using h

/-- The state of a density operator is normal. -/
lemma DensityOperator.isNormal_toState (ρ : DensityOperator H) : ρ.toState.IsNormal :=
  Channel.isNormal_of_upperScottContinuous ρ.upperScottContinuous_toState

end QuantumMechanics
