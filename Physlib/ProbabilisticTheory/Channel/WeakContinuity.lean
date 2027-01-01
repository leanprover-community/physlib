/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Physlib.ProbabilisticTheory.Channel.Reversible
public import Physlib.ProbabilisticTheory.State.Basic

/-!
# Evolutions with continuous expectation values

An evolution is weakly continuous when every expectation value depends continuously on time.

## i. Overview

The evolution of a system is a family `Φ` of channels. At time `t` the observable `A` has become
`Φ t A`. An experiment records the expectation values `ω (Φ t A)`, which should change continuously
with `t`. The observables themselves may jump in norm.

Whether an evolution is continuous depends on the states. A particle with a probability density
crosses a wall gradually. The probability to find a particle at an exact position behind the wall
jumps from zero to one. The set `S` of states is therefore part of the definition.

A reversible evolution is a homomorphism from the group of times to the reversible channels. If it
moves the states of `S` among themselves then continuity at time zero is enough. The same holds for
other groups of transformations such as translations and rotations.

## ii. Key results

- `Channel.IsWeaklyContinuous` : the expectation values in the states of `S` are continuous.
- `Channel.isWeaklyContinuous_iff_tendsto_one` : for a group of channels continuity at the
  identity is enough.
- `Channel.isWeaklyContinuous_iff_tendsto_zero` : for a reversible evolution continuity at time
  zero is enough.

## iii. Table of contents

- A. Weakly continuous evolutions
- B. Groups of channels

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory Filter Topology

namespace Channel

variable {P Q : ProbabilisticTheory} {ι κ : Type*} [TopologicalSpace ι] [TopologicalSpace κ]

/-! ## A. Weakly continuous evolutions -/

/-- An evolution `Φ` is weakly continuous in the states of `S` when the expectation value of every
observable in every state of `S` depends continuously on the time. -/
def IsWeaklyContinuous (S : Set Q.State) (Φ : ι → Channel P Q) : Prop :=
  ∀ A, ∀ ω ∈ S, Continuous fun t ↦ ω (Φ t A)

/-- An evolution that is continuous in the states of `T` is continuous in every smaller set. -/
lemma IsWeaklyContinuous.mono {S T : Set Q.State} {Φ : ι → Channel P Q}
    (h : IsWeaklyContinuous T Φ) (hST : S ⊆ T) : IsWeaklyContinuous S Φ :=
  fun A ω hω ↦ h A ω (hST hω)

/-- A continuous change of the time parameter preserves weak continuity. -/
lemma IsWeaklyContinuous.comp_continuous {S : Set Q.State} {Φ : ι → Channel P Q}
    (h : IsWeaklyContinuous S Φ) {τ : κ → ι} (hτ : Continuous τ) : IsWeaklyContinuous S (Φ ∘ τ) :=
  fun A ω hω ↦ (h A ω hω).comp hτ

/-! ## B. Groups of channels -/

/-- A group of channels that moves the states of `S` among themselves is weakly continuous exactly
when the expectation values are continuous at the identity. -/
lemma isWeaklyContinuous_iff_tendsto_one {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {S : Set P.State} {α : G →* Channel P P}
    (hS : ∀ g, Set.MapsTo (State.comap · (α g)) S S) :
    IsWeaklyContinuous S α ↔ ∀ A, ∀ ω ∈ S, Tendsto (fun g ↦ ω (α g A)) (𝓝 1) (𝓝 (ω A)) := by
  constructor
  · intro h A ω hω
    simpa using (h A ω hω).tendsto 1
  · intro h A ω hω
    rw [continuous_iff_continuousAt]
    intro g
    have hg : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      simpa using (continuous_const_mul g⁻¹).tendsto g
    refine ((h A _ (hS g hω)).comp hg).congr ?_
    intro k
    rw [Function.comp_apply, State.comap_apply, ← mul_apply, ← map_mul, mul_inv_cancel_left]

/-- A reversible evolution that moves the states of `S` among themselves is weakly continuous
exactly when the expectation values are continuous at time zero. -/
lemma isWeaklyContinuous_iff_tendsto_zero {T : Type*} [AddGroup T] [TopologicalSpace T]
    [SeparatelyContinuousAdd T] {S : Set P.State} {α : Multiplicative T →* Reversible P P}
    (hS : ∀ t, Set.MapsTo (State.comap · (α t).toChannel) S S) :
    IsWeaklyContinuous S (fun t : T ↦ (α (.ofAdd t)).toChannel) ↔
      ∀ A, ∀ ω ∈ S, Tendsto (fun t : T ↦ ω (α (.ofAdd t) A)) (𝓝 0) (𝓝 (ω A)) :=
  isWeaklyContinuous_iff_tendsto_one (α := Reversible.toChannelHom.comp α) hS

end Channel
