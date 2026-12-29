/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Physlib.ProbabilisticTheory.State.Basic
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Convergence of observables in expectation values

A state is normal exactly when it is continuous for the convergence of all normal expectation
values.

## i. Overview

Observables `Aᵢ` converge to `A` in a set `S` of states when the expectation values `ω Aᵢ` converge
to `ω A` in every state `ω` of `S`.

For the set of all normal states an increasing sequence of observables converges to its supremum.
A state is continuous for this convergence exactly when it is normal.

## ii. Key results

- `ProbabilisticTheory.State.WeakObservables` : the observables with the topology of the
  expectation values in a set of states.
- `ProbabilisticTheory.State.tendsto_weakObservables_iff` : convergence of the expectation values.
- `ProbabilisticTheory.State.continuousIn_iff_isNormal` : the normal states are the continuous
  states.
- `ProbabilisticTheory.State.continuousIn_iff_upperScottContinuous` : the same for suprema of all
  increasing families.

## iii. Table of contents

- A. Convergence in a set of states
- B. Normal states are continuous

## iv. References

* None.

-/

@[expose] public section

open Filter Topology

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

/-- A linear functional is continuous in the topology of `S` exactly when it is a linear
combination of states of `S`. -/
lemma continuous_weakObservables_iff_mem_span {φ : P.Observables →ₗ[ℝ] ℝ} :
    Continuous (φ ∘ (toWeakObservables S).symm) ↔
      φ ∈ Submodule.span ℝ (State.toLinearMap '' S) := by
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.IsWeak.continuous_eval
    (WeakBilin.pairing (Submodule.span ℝ (State.toLinearMap '' S)).subtype.flip) ⟨φ, h⟩⟩
  have key := (LinearMap.mem_span_iff_continuous
    (f := (Submodule.span ℝ (State.toLinearMap '' S)).subtype) φ).mpr
  rw [Submodule.coe_subtype, Subtype.range_coe, Submodule.span_eq] at key
  refine key (continuous_iff_le_induced.mpr ?_)
  rw [← induced_to_pi]
  exact h.le_induced

/-- A state `ω` is continuous in the states of `S` when its expectation values converge for all
observables whose expectation values converge in `S`. -/
def ContinuousIn (S : Set P.State) (ω : P.State) : Prop :=
  Continuous (ω ∘ (toWeakObservables S).symm)

/-! ## B. Normal states are continuous -/

/-- A state is normal exactly when it is continuous in the normal states. -/
lemma continuousIn_iff_isNormal {ω : P.State} :
    ω.ContinuousIn {φ | φ.IsNormal} ↔ ω.IsNormal := by
  refine continuous_weakObservables_iff_mem_span (φ := ω.toLinearMap).trans
    ⟨fun h A B hA hB ↦ ?_, fun h ↦ Submodule.subset_span ⟨ω, h, rfl⟩⟩
  exact isLUB_of_tendsto_atTop ((OrderHomClass.mono ω).comp hA) <|
    tendsto_apply_of_mem_span (S := {φ | φ.IsNormal}) (fun φ hφ ↦
      tendsto_atTop_isLUB ((OrderHomClass.mono φ).comp hA) (hφ A B hA hB)) h

/-- A state preserves suprema of all increasing families exactly when it is continuous in the
states with this property. -/
lemma continuousIn_iff_upperScottContinuous {ω : P.State} :
    ω.ContinuousIn {φ | UpperScottContinuous φ} ↔ UpperScottContinuous ω := by
  refine continuous_weakObservables_iff_mem_span (φ := ω.toLinearMap).trans
    ⟨fun h d hd hdir B hB ↦ ?_, fun h ↦ Submodule.subset_span ⟨ω, h, rfl⟩⟩
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  have hmono (φ : P.State) : Monotone fun A : d ↦ φ A :=
    (OrderHomClass.mono φ).comp (Subtype.val_monotone _)
  rw [Set.image_eq_range]
  exact isLUB_of_tendsto_atTop (hmono ω) <|
    tendsto_apply_of_mem_span (S := {φ | UpperScottContinuous φ}) (fun φ hφ ↦
      tendsto_atTop_isLUB (hmono φ) (Set.image_eq_range φ d ▸ hφ hd hdir hB)) h

end ProbabilisticTheory.State
