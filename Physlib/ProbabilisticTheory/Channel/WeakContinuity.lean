/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Reversible
public import Physlib.ProbabilisticTheory.State.WeakTopology

/-!
# Evolutions with continuous expectation values

An evolution is weakly continuous when every expectation value depends continuously on time.

## i. Overview

An evolution is described by a channel `Φ t` for each time `t`. It is weakly continuous in a set
`S` of states when the expectation value `ω (Φ t A)` is continuous in `t` for every state `ω` of `S`
and every observable `A`. The observables do not have to be continuous in norm.

The set `S` matters. When a particle is translated the probability to find it in a region changes
continuously if its position has a probability density. For a particle at an exact position this
probability jumps.

## ii. Key results

- `Channel.IsWeaklyContinuous` : the expectation values in the states of `S` are continuous.
- `Channel.isWeaklyContinuous_iff_continuous_toWeakObservables` : weak continuity is continuity of
  the evolving observables in the topology of the expectation values.
- `Channel.isWeaklyContinuous_iff_continuousAt_one` : for reversible evolutions continuity at
  the identity is enough.

## iii. Table of contents

- A. Weakly continuous evolutions
- B. Reversible evolutions

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory Filter Topology

namespace Channel

variable {P Q : ProbabilisticTheory} {ι : Type*} [TopologicalSpace ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ## A. Weakly continuous evolutions -/

/-- An evolution `Φ` is weakly continuous in a set `S` of states when the expectation value
`ω (Φ t A)` is continuous in the time `t` for every observable `A` and every state `ω` of `S`. -/
def IsWeaklyContinuous (S : Set Q.State) (Φ : ι → Channel P Q) : Prop :=
  ∀ A, ∀ ω ∈ S, Continuous fun t ↦ ω (Φ t A)

/-- An evolution is weakly continuous exactly when every observable evolves continuously in the
topology of the expectation values. -/
lemma isWeaklyContinuous_iff_continuous_toWeakObservables {S : Set Q.State}
    {Φ : ι → Channel P Q} :
    IsWeaklyContinuous S Φ ↔ ∀ A, Continuous fun t ↦ State.toWeakObservables S (Φ t A) := by
  simp only [IsWeaklyContinuous, continuous_iff_continuousAt, ContinuousAt,
    State.tendsto_weakObservables_iff]
  grind

/-! ## B. Reversible evolutions -/

/-- A group of reversible transformations is weakly continuous exactly when the expectation values
are continuous at the identity. -/
lemma isWeaklyContinuous_iff_continuousAt_one {S : Set P.State} {Φ : G →* Reversible P P} :
    IsWeaklyContinuous S (fun g ↦ (Φ g).toChannel) ↔
      ∀ A, ∀ ω ∈ S, ContinuousAt (fun g ↦ ω (Φ g A)) 1 := by
  refine ⟨fun h A ω hω ↦ (h A ω hω).continuousAt, fun h A ω hω ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, ← map_mul_right_nhds_one g, tendsto_map'_iff]
  simpa [Function.comp_def, ContinuousAt] using h (Φ g A) ω hω

end Channel
