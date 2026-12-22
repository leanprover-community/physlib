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
# The weak topology of a set of states

Observables converge weakly in a set of states when their expectation values converge in every
state of the set.

## i. Overview

A set of states defines a topology on the observables. Observables converge in this topology when
their expectation values converge in every state of the set.

## ii. Key results

- `ProbabilisticTheory.State.WeakObservables` : the observables with the weak topology of a set of
  states.
- `ProbabilisticTheory.State.tendsto_weakObservables_iff` : convergence in every state of the set.
- `ProbabilisticTheory.State.continuous_weakObservables_iff_mem_span` : the continuous linear
  functionals.

## iii. Table of contents

- A. The weak topology of a set of states

## iv. References

* None.

-/

@[expose] public section

open Filter Topology

namespace ProbabilisticTheory.State

variable {P : ProbabilisticTheory} {ι : Type*}

/-! ## A. The weak topology of a set of states -/

/-- The observables with the weakest topology in which the expectation values in the states of `S`
are continuous. -/
abbrev WeakObservables (S : Set P.State) : Type _ :=
  WeakBilin (Submodule.span ℝ (State.toLinearMap '' S)).subtype.flip

/-- An observable as a point of the weak topology of the states in `S`. -/
def toWeakObservables (S : Set P.State) : P.Observables ≃ₗ[ℝ] WeakObservables S :=
  LinearEquiv.refl ℝ _

/-- Observables converge in the weak topology of the states in `S` exactly when their expectation
values converge in every state of `S`. -/
lemma tendsto_weakObservables_iff (S : Set P.State) {l : Filter ι} {u : ι → P.Observables}
    {A : P.Observables} :
    Tendsto (toWeakObservables S ∘ u) l (𝓝 (toWeakObservables S A)) ↔
      ∀ ω ∈ S, Tendsto (ω ∘ u) l (𝓝 (ω A)) := by
  rw [(LinearMap.IsWeak.isInducing (WeakBilin.pairing _)).tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro hu ω hω
    exact hu ⟨ω.toLinearMap, Submodule.subset_span ⟨ω, hω, rfl⟩⟩
  · intro hu φ
    refine LinearMap.tendsto_apply_of_mem_span (f := LinearMap.applyₗ ∘ u)
      (g := LinearMap.applyₗ A) ?_ φ.property
    rintro _ ⟨ω, hω, rfl⟩
    exact hu ω hω

/-- A linear functional is continuous in the weak topology of the states in `S` exactly when it is a
real linear combination of states of `S`. -/
lemma continuous_weakObservables_iff_mem_span (S : Set P.State) (φ : P.Observables →ₗ[ℝ] ℝ) :
    Continuous (φ ∘ (toWeakObservables S).symm) ↔
      φ ∈ Submodule.span ℝ (State.toLinearMap '' S) := by
  constructor
  · intro h
    have key := (LinearMap.mem_span_iff_continuous
      (f := (Submodule.span ℝ (State.toLinearMap '' S)).subtype) φ).mpr
    rw [Submodule.coe_subtype, Subtype.range_coe, Submodule.span_eq] at key
    refine key (continuous_iff_le_induced.mpr ?_)
    rw [← induced_to_pi]
    exact h.le_induced
  · intro h
    exact LinearMap.IsWeak.continuous_eval
      (WeakBilin.pairing (Submodule.span ℝ (State.toLinearMap '' S)).subtype.flip) ⟨φ, h⟩

end ProbabilisticTheory.State
