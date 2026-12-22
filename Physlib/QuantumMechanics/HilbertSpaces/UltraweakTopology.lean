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

The states of all density operators define the ultraweak topology on the bounded observables.
Observables `Aᵢ` converge ultraweakly to `A` exactly when `tr (Aᵢ T)` converges to `tr (A T)` for
every trace-class operator `T`. The states that are continuous in this topology are the states of
density operators.

## ii. Key results

- `QuantumMechanics.UltraweakObservables` : the observables with the ultraweak topology.
- `QuantumMechanics.tendsto_ultraweak_iff` : ultraweak convergence.
- `QuantumMechanics.IsUltraweaklyContinuous` : ultraweakly continuous states.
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

open Filter Topology ProbabilisticTheory ContinuousLinearMap InnerProductSpace TraceClass
open scoped ComplexOrder InnerProductSpace ComplexStarModule

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The ultraweak topology -/

variable (H) in
/-- The bounded observables with the topology of the states of all density operators. -/
abbrev UltraweakObservables : Type _ :=
  State.WeakObservables (Set.range (DensityOperator.toState (H := H)))

variable (H) in
/-- A bounded observable as a point of the ultraweak topology. -/
noncomputable abbrev toUltraweak : (quantum H).Observables ≃ₗ[ℝ] UltraweakObservables H :=
  State.toWeakObservables _

/-- A state is ultraweakly continuous when its expectation values are continuous in the ultraweak
topology. -/
def IsUltraweaklyContinuous (ω : (quantum H).State) : Prop :=
  Continuous (ω ∘ (toUltraweak H).symm)

/-- Observables `Aᵢ` converge ultraweakly to `A` exactly when `tr (Aᵢ T)` converges to `tr (A T)`
for every trace-class operator `T`. -/
lemma tendsto_ultraweak_iff {ι : Type*} {l : Filter ι} {A : ι → (quantum H).Observables}
    {B : (quantum H).Observables} :
    Tendsto (toUltraweak H ∘ A) l (𝓝 (toUltraweak H B)) ↔
      ∀ T : TraceClass H, Tendsto (fun i ↦ traceFunctional T (A i)) l
        (𝓝 (traceFunctional T B)) := by
  rw [State.tendsto_weakObservables_iff, Set.forall_mem_range]
  constructor
  · intro h T
    refine LinearMap.tendsto_apply_of_mem_span
      (f := ContinuousLinearMap.toLinearMap ∘ tracePairing (H := H) ∘ Subtype.val ∘ A)
      (g := (tracePairing (H := H) B : TraceClass H →ₗ[ℂ] ℂ)) ?_
      (DensityOperator.span_eq_top (H := H) ▸ Submodule.mem_top)
    rintro _ ⟨ρ, rfl⟩
    have hlim := (Complex.continuous_ofReal.tendsto _).comp (h ρ)
    rw [DensityOperator.coe_toState_apply] at hlim
    refine hlim.congr ?_
    intro i
    exact DensityOperator.coe_toState_apply ρ (A i)
  · intro h ρ
    simpa only [Function.comp_def, traceFunctional_apply, ← DensityOperator.coe_toState_apply,
      Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp (h ρ.1)

/-! ## B. Ultraweakly continuous states -/

/-- The state of a density operator is ultraweakly continuous. -/
lemma isUltraweaklyContinuous_toState (ρ : DensityOperator H) :
    IsUltraweaklyContinuous ρ.toState :=
  (State.continuous_weakObservables_iff_mem_span _ ρ.toState.toLinearMap).mpr
    (Submodule.subset_span ⟨_, ⟨ρ, rfl⟩, rfl⟩)

/-- A real linear combination of states of density operators is given by a trace-class
operator. -/
lemma exists_trace_of_mem_span {φ : (quantum H).Observables →ₗ[ℝ] ℝ}
    (hφ : φ ∈ Submodule.span ℝ
      (State.toLinearMap '' Set.range (DensityOperator.toState (H := H)))) :
    ∃ T : TraceClass H, ∀ A : (quantum H).Observables, (φ A : ℂ) = traceFunctional T A := by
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
    refine ⟨(r : ℂ) • T, ?_⟩
    intro A
    simp [hT]

/-- An ultraweakly continuous state is given by a trace-class operator. -/
lemma exists_trace_of_continuous {ω : (quantum H).State}
    (hω : IsUltraweaklyContinuous ω) :
    ∃ T : TraceClass H, ∀ A : 𝓑(H), ω.extend A = traceFunctional T A := by
  obtain ⟨T, hT⟩ := exists_trace_of_mem_span
    ((State.continuous_weakObservables_iff_mem_span _ ω.toLinearMap).mp hω)
  refine ⟨T, ?_⟩
  intro A
  rw [← realPart_add_I_smul_imaginaryPart A]
  simp only [map_add, map_smul, State.extend_apply, ← hT]
  rfl

/-- A trace-class operator that gives a state is positive. -/
lemma toOperator_nonneg_of_extend_eq {ω : (quantum H).State} {T : TraceClass H}
    (hT : ∀ A : 𝓑(H), ω.extend A = traceFunctional T A) : 0 ≤ T.toOperator := by
  refine nonneg_iff_isPositive.mpr ((isPositive_iff_complex _).mpr ?_)
  intro x
  have hx := map_nonneg ω.extend (nonneg_iff_isPositive.mpr (isPositive_rankOne_self (𝕜 := ℂ) x))
  rw [hT, traceFunctional_apply, trace_rankOne_smul] at hx
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (star_nonneg_iff.mpr hx)
  rw [Complex.star_def, inner_conj_symm] at hre him
  exact ⟨Complex.ext rfl him, hre⟩

/-- Every ultraweakly continuous state is the state of a density operator. -/
lemma exists_toState_eq {ω : (quantum H).State} (hω : IsUltraweaklyContinuous ω) :
    ∃ ρ : DensityOperator H, ρ.toState = ω := by
  obtain ⟨T, hT⟩ := exists_trace_of_continuous hω
  have htr : T.trace = 1 := by
    rw [← one_smul 𝓑(H) T, ← traceFunctional_apply, ← hT, State.extend_one]
  refine ⟨⟨T, toOperator_nonneg_of_extend_eq hT, htr⟩, ?_⟩
  ext A
  refine Complex.ofReal_injective ?_
  rw [DensityOperator.coe_toState_apply, ← traceFunctional_apply, ← hT, State.extend_apply]

/-- The density operators are the ultraweakly continuous states. -/
noncomputable def densityOperatorEquiv :
    DensityOperator H ≃ {ω : (quantum H).State // IsUltraweaklyContinuous ω} :=
  .ofBijective (Subtype.coind DensityOperator.toState isUltraweaklyContinuous_toState)
    ⟨Subtype.coind_injective _ DensityOperator.toState_injective, by
      rintro ⟨ω, hω⟩
      obtain ⟨ρ, hρ⟩ := exists_toState_eq hω
      exact ⟨ρ, Subtype.ext hρ⟩⟩

end QuantumMechanics
