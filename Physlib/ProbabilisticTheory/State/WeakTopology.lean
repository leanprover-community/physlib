/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Physlib.ProbabilisticTheory.State.Metric

/-!
# Convergence of observables in expectation values

Observables converge when their expectation values converge in every state of a chosen set.

## i. Overview

Take the observable that asks whether a particle is within the distance `n` of the origin. As `n`
grows its expectation value tends to one for every probability distribution of the particle. The
observables still do not converge to the certain outcome in norm. For every `n` the particle can be
farther away than `n` and then the expectation value is zero.

An experiment measures expectation values. This file therefore defines a weaker convergence than the
one in norm. Observables `Aᵢ` converge to `B` in a set `S` of states when the expectation values
`ω Aᵢ` converge to `ω B` for every state `ω` of `S`. The set `S` contains the states that can be
prepared, such as the density operators of a quantum system. This case is called ultraweak
convergence.

Time evolution needs this convergence as well. The expectation values of a system can be continuous
in time while its observables are not continuous in norm.

## ii. Key results

- `ProbabilisticTheory.State.WeakObservables` : the observables with the topology of the
  expectation values in a set of states.
- `ProbabilisticTheory.State.tendsto_weakObservables_iff` : observables converge when their
  expectation values converge.
- `ProbabilisticTheory.State.continuous_toWeakObservables` : convergence in norm implies convergence
  of the expectation values.
- `ProbabilisticTheory.State.tendsto_toWeakObservables_of_isLUB` : an increasing sequence of
  observables converges to its supremum in all normal states.

## iii. Table of contents

- A. Convergence in a set of states
- B. Comparison with convergence in norm

## iv. References

* None.

-/

@[expose] public section

open Filter Topology ProbabilisticTheory

namespace ProbabilisticTheory.State

variable {P : ProbabilisticTheory} {ι : Type*} {l : Filter ι} {S : Set P.State}

/-! ## A. Convergence in a set of states -/

/-- The observables with the weakest topology in which the expectation values in the states of `S`
are continuous. -/
abbrev WeakObservables (S : Set P.State) : Type _ :=
  WeakBilin (Submodule.span ℝ (State.toLinearMap '' S)).subtype.flip

/-- An observable as a point of the topology of the states in `S`. -/
def toWeakObservables (S : Set P.State) : P.Observables ≃ₗ[ℝ] WeakObservables S :=
  LinearEquiv.refl ℝ _

/-- If expectation values converge in the states of `S` then they converge in all linear
combinations of these states. -/
lemma tendsto_apply_of_mem_span {A : ι → P.Observables} {B : P.Observables}
    (h : ∀ ω ∈ S, Tendsto (fun i ↦ ω (A i)) l (𝓝 (ω B))) {φ : P.Observables →ₗ[ℝ] ℝ}
    (hφ : φ ∈ Submodule.span ℝ (State.toLinearMap '' S)) :
    Tendsto (fun i ↦ φ (A i)) l (𝓝 (φ B)) := by
  induction hφ using Submodule.span_induction with
  | mem _ hω =>
    obtain ⟨ω, hω, rfl⟩ := hω
    exact h ω hω
  | zero => exact tendsto_const_nhds
  | add _ _ _ _ hφ hψ => exact hφ.add hψ
  | smul c _ _ hφ => exact hφ.const_mul c

/-- Observables converge in the topology of `S` exactly when their expectation values converge in
every state of `S`. -/
lemma tendsto_weakObservables_iff {A : ι → P.Observables} {B : P.Observables} :
    Tendsto (fun i ↦ toWeakObservables S (A i)) l (𝓝 (toWeakObservables S B)) ↔
      ∀ ω ∈ S, Tendsto (fun i ↦ ω (A i)) l (𝓝 (ω B)) := by
  rw [(LinearMap.IsWeak.isInducing (WeakBilin.pairing _)).tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h ω hω ↦ h ⟨ω.toLinearMap, Submodule.subset_span ⟨ω, hω, rfl⟩⟩,
    fun h φ ↦ tendsto_apply_of_mem_span h φ.2⟩

/-! ## B. Comparison with convergence in norm -/

/-- Observables that converge in norm converge in every set of states. -/
lemma continuous_toWeakObservables (S : Set P.State) : Continuous (toWeakObservables S) := by
  rw [continuous_iff_continuousAt]
  intro A
  refine tendsto_weakObservables_iff.mpr fun ω _ ↦ Continuous.tendsto ?_ A
  exact AddMonoidHomClass.continuous_of_bound ω 1 fun B ↦
    (ω.abs_apply_le_orderUnitNorm B).trans_eq (one_mul _).symm

/-- An increasing sequence of observables converges to its supremum in all normal states. -/
lemma tendsto_toWeakObservables_of_isLUB {A : ℕ → P.Observables} {B : P.Observables}
    (hA : Monotone A) (hB : IsLUB (Set.range A) B) :
    Tendsto (toWeakObservables {ω | ω.IsNormal} ∘ A) atTop (𝓝 (toWeakObservables _ B)) :=
  tendsto_weakObservables_iff.mpr fun ω hω ↦
    tendsto_atTop_isLUB ((OrderHomClass.mono ω).comp hA) (hω A B hA hB)

end ProbabilisticTheory.State
