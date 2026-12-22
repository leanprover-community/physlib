/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.State.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Physlib.Mathematics.ForMathlib.TendstoSpan
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Weak convergence of observables through selected states

A family of states determines a topology in which convergence is tested by its expectations.

## i. Overview

A family of states tests observables by their expectation values. Observables converge in the
weak topology of the family when their expectation values converge in every state of the family.
The continuous linear functionals in this topology are the real linear combinations of the states
of the family.

## ii. Key results

- `ProbabilisticTheory.State.WeakObservables` : the observables with the weak topology of a family
  of states.
- `ProbabilisticTheory.State.tendsto_weakObservables_iff` : convergence in every state of the
  family.
- `ProbabilisticTheory.State.continuous_weakObservables_iff_mem_selectedSpan` : the continuous
  functionals are the linear combinations of the states.

## iii. Table of contents

- A. The weak topology of a family of states

## iv. References

* None.

-/

@[expose] public section

open Filter Topology

namespace ProbabilisticTheory.State

variable {P : ProbabilisticTheory} {ι : Type*}

/-! ## A. The weak topology of a family of states -/

/-- The real linear span of the expectation functionals of the selected states. -/
abbrev selectedSpan (S : Set P.State) : Submodule ℝ (P.Observables →ₗ[ℝ] ℝ) :=
  Submodule.span ℝ (State.toLinearMap '' S)

/-- The evaluation pairing of observables with the span of selected expectations. -/
abbrev selectedPairing (S : Set P.State) :
    P.Observables →ₗ[ℝ] selectedSpan S →ₗ[ℝ] ℝ :=
  (selectedSpan S).subtype.flip

/-- Observables with the weak topology induced by the selected expectations. -/
abbrev WeakObservables (S : Set P.State) := WeakBilin (selectedPairing S)

/-- Regard an observable as a point of the selected weak topology. -/
def toWeakObservables (S : Set P.State) : P.Observables → WeakObservables S := id

/-- An observable limit in the selected topology is equivalent to convergence in each selected
state. -/
lemma tendsto_weakObservables_iff (S : Set P.State) {l : Filter ι}
    {u : ι → WeakObservables S} {A : WeakObservables S} :
    Tendsto u l (𝓝 A) ↔ ∀ ω ∈ S, Tendsto (ω ∘ u) l (𝓝 (ω A)) := by
  have h : IsInducing (fun (B : WeakObservables S) (φ : selectedSpan S) ↦ φ.val B) := ⟨rfl⟩
  rw [h.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro hu ω hω
    exact hu ⟨ω.toLinearMap, Submodule.subset_span ⟨ω, hω, rfl⟩⟩
  · intro hu φ
    let eval : P.Observables →ₗ[ℝ] (P.Observables →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ := LinearMap.applyₗ
    refine LinearMap.tendsto_apply_of_mem_span (f := eval ∘ u) (g := eval A) ?_ φ.property
    rintro _ ⟨ω, hω, rfl⟩
    exact hu ω hω

/-- A linear functional is continuous in the selected topology exactly when it is a real linear
combination of the selected states. -/
lemma continuous_weakObservables_iff_mem_selectedSpan (S : Set P.State)
    (φ : P.Observables →ₗ[ℝ] ℝ) :
    Continuous (fun A : WeakObservables S ↦ φ A) ↔ φ ∈ selectedSpan S := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (selectedPairing S)) ⟨φ, h⟩⟩
  have key := (LinearMap.mem_span_iff_continuous (f := (selectedSpan S).subtype) φ).mpr
  rw [Submodule.coe_subtype, Subtype.range_coe, Submodule.span_eq] at key
  refine key (continuous_iff_le_induced.mpr ?_)
  rw [← induced_to_pi]
  exact h.le_induced

end ProbabilisticTheory.State
