/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.State.WeakTopology
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Ultraweakly continuous states

The ultraweakly continuous states are exactly the states of density operators.

## i. Overview

The values in the states of all density operators define a topology on the bounded observables.
Observables `Aᵢ` converge to `A` in this topology exactly when `tr (Aᵢ T)` converges to
`tr (A T)` for every trace-class operator `T`. This is the ultraweak topology.

A state that is continuous in this topology is a real linear combination of states of density
operators. It therefore sends `A` to `tr (A T)` for a trace-class operator `T`. Since the state
is positive and normalized, the operator `T` is a density operator.

## ii. Key results

- `QuantumMechanics.UltraweakObservables` : the observables with the ultraweak topology.
- `QuantumMechanics.tendsto_ultraweak_iff` : ultraweak convergence.
- `QuantumMechanics.densityOperatorEquiv` : the density operators are the ultraweakly continuous
  states.

## iii. Table of contents

- A. The ultraweak topology
- B. Ultraweakly continuous states

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open Filter Topology ProbabilisticTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProductSpace ComplexStarModule

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The ultraweak topology -/

variable (H) in
/-- The bounded observables with the topology of the states of all density operators. -/
abbrev UltraweakObservables := State.WeakObservables (Set.range (DensityOperator.toState (H := H)))

/-- Observables converge ultraweakly exactly when their traces with all trace-class operators
converge. -/
lemma tendsto_ultraweak_iff {ι : Type*} {l : Filter ι} {u : ι → (quantum H).Observables}
    {A : (quantum H).Observables} :
    Tendsto (State.toWeakObservables _ ∘ u : ι → UltraweakObservables H) l
        (𝓝 (State.toWeakObservables _ A)) ↔
      ∀ T : TraceClass H, Tendsto (fun i ↦ ((u i : 𝓑(H)) • T).trace) l
        (𝓝 ((A : 𝓑(H)) • T).trace) := by
  rw [State.tendsto_weakObservables_iff, Set.forall_mem_range]
  change (∀ ρ : DensityOperator H, Tendsto (fun i ↦ ρ.toState (u i)) l (𝓝 (ρ.toState A))) ↔ _
  refine ⟨fun h T ↦ ?_, fun h ρ ↦ ?_⟩
  · have hT : T ∈ Submodule.span ℂ {ρ : TraceClass H | 0 ≤ ρ.toOperator ∧ ρ.trace = 1} := by
      rw [DensityOperator.span_eq_top]
      exact Submodule.mem_top
    let f (B : 𝓑(H)) := TraceClass.trace ∘ₗ DistribSMul.toLinearMap ℂ (TraceClass H) B
    refine LinearMap.tendsto_apply_of_mem_span (f := fun i ↦ f (u i)) (g := f A) ?_ hT
    intro ρ hρ
    have hlim := (Complex.continuous_ofReal.tendsto _).comp (h ⟨ρ, hρ⟩)
    rw [DensityOperator.coe_toState_apply] at hlim
    exact hlim.congr fun i ↦ DensityOperator.coe_toState_apply ⟨ρ, hρ⟩ (u i)
  · simpa only [Function.comp_def, ← DensityOperator.coe_toState_apply, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (h ρ.1)

/-! ## B. Ultraweakly continuous states -/

/-- A real linear combination of states of density operators is given by a trace-class
operator. -/
lemma exists_trace_of_mem_span {φ : (quantum H).Observables →ₗ[ℝ] ℝ}
    (hφ : φ ∈ State.selectedSpan (Set.range (DensityOperator.toState (H := H)))) :
    ∃ T : TraceClass H, ∀ A : (quantum H).Observables, (φ A : ℂ) = ((A : 𝓑(H)) • T).trace := by
  induction hφ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, ⟨ρ, rfl⟩, rfl⟩ := h
    exact ⟨ρ.1, ρ.coe_toState_apply⟩
  | zero => exact ⟨0, by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨S, hS⟩ := hφ
    obtain ⟨T, hT⟩ := hψ
    exact ⟨S + T, by simp [hS, hT]⟩
  | smul r φ _ hφ =>
    obtain ⟨T, hT⟩ := hφ
    refine ⟨(r : ℂ) • T, fun A ↦ ?_⟩
    rw [smul_comm, map_smul, ← hT]
    simp

/-- An ultraweakly continuous state is given by a trace-class operator. -/
lemma exists_trace_of_continuous {ω : (quantum H).State}
    (hω : Continuous fun A : UltraweakObservables H ↦ ω A) :
    ∃ T : TraceClass H, ∀ A : 𝓑(H), ω.extend A = (A • T).trace := by
  obtain ⟨T, hT⟩ := exists_trace_of_mem_span
    ((State.continuous_weakObservables_iff_mem_selectedSpan _ ω.toLinearMap).mp hω)
  have h (A : (quantum H).Observables) : ω.extend (A : 𝓑(H)) = ((A : 𝓑(H)) • T).trace :=
    (State.extend_apply ω A).trans (hT A)
  refine ⟨T, fun A ↦ ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart A]
  simp only [map_add, map_smul, add_smul, smul_assoc, h]

/-- A trace-class operator that gives a state is a density operator. -/
lemma isDensity_of_extend {ω : (quantum H).State} {T : TraceClass H}
    (h : ∀ A : 𝓑(H), ω.extend A = (A • T).trace) : 0 ≤ T.toOperator ∧ T.trace = 1 := by
  refine ⟨nonneg_iff_isPositive.mpr ((isPositive_iff_complex _).mpr fun x ↦ ?_), ?_⟩
  · have hx := map_nonneg ω.extend
      (nonneg_iff_isPositive.mpr (isPositive_rankOne_self (𝕜 := ℂ) x))
    rw [h, TraceClass.trace_rankOne_smul] at hx
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (star_nonneg_iff.mpr hx)
    rw [Complex.star_def, inner_conj_symm] at hre him
    exact ⟨Complex.ext rfl him, hre⟩
  · rw [← one_smul 𝓑(H) T, ← h, State.extend_one]

/-- The state of a density operator is ultraweakly continuous. -/
lemma DensityOperator.continuous_toState (ρ : DensityOperator H) :
    Continuous fun A : UltraweakObservables H ↦ ρ.toState A :=
  (State.continuous_weakObservables_iff_mem_selectedSpan _ ρ.toState.toLinearMap).mpr
    (Submodule.subset_span ⟨_, ⟨ρ, rfl⟩, rfl⟩)

/-- Every ultraweakly continuous state is the state of a density operator. -/
lemma exists_toState_eq {ω : (quantum H).State}
    (hω : Continuous fun A : UltraweakObservables H ↦ ω A) :
    ∃ ρ : DensityOperator H, ρ.toState = ω := by
  obtain ⟨T, hT⟩ := exists_trace_of_continuous hω
  refine ⟨⟨T, isDensity_of_extend hT⟩, Channel.ext fun A ↦ Complex.ofReal_injective ?_⟩
  rw [DensityOperator.coe_toState_apply, ← hT, State.extend_apply]

/-- The density operators are the ultraweakly continuous states. -/
noncomputable def densityOperatorEquiv : DensityOperator H ≃
    {ω : (quantum H).State // Continuous fun A : UltraweakObservables H ↦ ω A} :=
  .ofBijective (fun ρ ↦ ⟨ρ.toState, ρ.continuous_toState⟩)
    ⟨fun _ _ h ↦ DensityOperator.toState_injective (congrArg Subtype.val h),
      fun ω ↦ (exists_toState_eq ω.2).imp fun _ ↦ Subtype.ext⟩

end QuantumMechanics
