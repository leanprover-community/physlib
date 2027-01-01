/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Physlib.ProbabilisticTheory.Channel.Reversible
public import Physlib.ProbabilisticTheory.State.Pairing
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

An evolution is Markovian when it has no memory. The channels then form a semigroup, so evolving for
a time `s + t` is the same as evolving for `t` and then for `s`.

## ii. Key results

- `Channel.IsWeaklyContinuous` : the expectation values in the states of `S` are continuous.
- `Channel.isWeaklyContinuous_iff_continuous_toWeakObservables` : weak continuity is continuity of
  the evolving observables in the topology of the expectation values.
- `Channel.isWeaklyContinuous_iff_continuousAt_one` : for reversible evolutions continuity at
  the identity is enough.
- `Channel.isWeaklyContinuous_of_continuousAt_zero` : a Markovian evolution is weakly continuous
  when the states evolve continuously at time zero.

## iii. Table of contents

- A. Weakly continuous evolutions
- B. Reversible evolutions
- C. Markovian evolutions

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory Filter Topology NNReal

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

/-! ## C. Markovian evolutions -/

/-- A state that evolves continuously at time zero under a Markovian evolution evolves continuously
at all times. -/
lemma continuous_comap_of_continuousAt_zero {Φ : AddChar ℝ≥0 (Channel P P)} {ω : P.State}
    (h : ContinuousAt (fun t ↦ ω.comap (Φ t)) 0) : Continuous fun t ↦ ω.comap (Φ t) := by
  refine (Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun {s t} hst ↦ ?_⟩
  wlog hle : s ≤ t generalizing s t
  · rw [dist_comm] at hst ⊢
    exact this hst (le_of_not_ge hle)
  obtain ⟨u, rfl⟩ := exists_add_of_le hle
  rw [dist_comm, add_comm, AddChar.map_add_eq_mul, State.comap_mul]
  refine (State.dist_comap_le _ ω (Φ s)).trans_lt ?_
  simpa using @hball u (by simpa [NNReal.dist_eq] using hst)

/-- A Markovian evolution is weakly continuous when the states evolve continuously at time zero. -/
lemma isWeaklyContinuous_of_continuousAt_zero {Φ : AddChar ℝ≥0 (Channel P P)} {S : Set P.State}
    (h : ∀ ω ∈ S, ContinuousAt (fun t ↦ ω.comap (Φ t)) 0) : IsWeaklyContinuous S Φ := by
  intro A ω hω
  exact (State.continuous_apply A).comp (continuous_comap_of_continuousAt_zero (h ω hω))

end Channel
