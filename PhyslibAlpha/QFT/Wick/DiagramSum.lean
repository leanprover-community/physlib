/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Symmetry
public import Mathlib.Algebra.BigOperators.Field

/-!
# Sums over unlabelled Wick diagrams

Select one representative per diagram and sum its weight divided by its symmetry factor.

## i. Overview

A list of labelled contractions, such as the output of `pairings`, fixes the order in
which we search for representatives. For each diagram we keep the first contraction
in the list. When all allowed relabellings preserve the list's membership, the diagrams
partition the set of contractions. Invariant weights can then be evaluated once per diagram.

## ii. Key results

- `existsUnique_representative` identifies the unique representative of each contraction.
- `sum_diagram_weights` converts the normalized labelled sum into a sum over diagrams.

## iii. Table of contents

- A. Representatives of Wick diagrams
- B. Sum over diagrams

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
  (ρ : G →* Equiv.Perm ι) (xs : List (ι → ι))

/-!
## A. Representatives of Wick diagrams
-/

/-- Keep the first labelled contraction encountered in each diagram. -/
def diagramRepresentatives : Finset (ι → ι) :=
  xs.toFinset.filter fun p => xs.find? (fun q => q ∈ diagram ρ p) = some p

lemma mem_diagramRepresentatives {p : ι → ι} :
    p ∈ diagramRepresentatives ρ xs ↔ xs.find? (fun q => q ∈ diagram ρ p) = some p := by
  rw [diagramRepresentatives, Finset.mem_filter, List.mem_toFinset, and_iff_right_of_imp]
  exact List.mem_of_find?_eq_some

lemma representative_mem {p : ι → ι} (hp : p ∈ diagramRepresentatives ρ xs) :
    p ∈ xs :=
  List.mem_of_find?_eq_some ((mem_diagramRepresentatives ρ xs).mp hp)

/-- Every listed contraction belongs to exactly one of the represented diagrams. -/
lemma existsUnique_representative {p : ι → ι} (hp : p ∈ xs) :
    ∃! q, q ∈ diagramRepresentatives ρ xs ∧ p ∈ diagram ρ q := by
  cases h : xs.find? (fun q => q ∈ diagram ρ p) with
  | none =>
    exact absurd (decide_eq_true ((diagram_eq_iff ρ p p).mp rfl))
      (List.find?_eq_none.mp h p hp)
  | some q =>
    have hq := List.find?_some h
    have he := (diagram_eq_iff ρ p q).mpr (of_decide_eq_true hq)
    refine ⟨q, ⟨?_, (diagram_eq_iff ρ q p).mp he.symm⟩, ?_⟩
    · rw [mem_diagramRepresentatives, he]
      exact h
    rintro r ⟨hr, hpr⟩
    rw [mem_diagramRepresentatives, ← (diagram_eq_iff ρ r p).mpr hpr] at hr
    exact Option.some.inj (hr.symm.trans h)

/-!
## B. Sum over diagrams
-/

/-- The represented diagrams partition a family closed under allowed relabellings. -/
lemma biUnion_diagramRepresentatives (closed : ∀ p ∈ xs, ∀ g, relabel ρ g p ∈ xs) :
    (diagramRepresentatives ρ xs).biUnion (diagram ρ) = xs.toFinset := by
  ext p
  rw [Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, hp⟩
    obtain ⟨g, rfl⟩ := (mem_diagram ρ q p).mp hp
    exact closed q (representative_mem ρ xs hq) g
  · exact fun hp => (existsUnique_representative ρ xs hp).exists

lemma pairwiseDisjoint_diagramRepresentatives :
    (diagramRepresentatives ρ xs : Set (ι → ι)).PairwiseDisjoint (diagram ρ) := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro r hrp hrq
  have he := ((diagram_eq_iff ρ p r).mpr hrp).symm.trans ((diagram_eq_iff ρ q r).mpr hrq)
  have h := (mem_diagramRepresentatives ρ xs).mp hp
  rw [he] at h
  exact hne (Option.some.inj (h.symm.trans ((mem_diagramRepresentatives ρ xs).mp hq)))

/-- Divide the labelled Wick sum by the order of the relabelling group, or equivalently
divide each diagram's weight by its own symmetry factor. -/
lemma sum_diagram_weights {K : Type} [Field K] [CharZero K] (weight : (ι → ι) → K)
    (closed : ∀ p ∈ xs, ∀ g, relabel ρ g p ∈ xs)
    (hw : ∀ p ∈ xs, ∀ g, weight (relabel ρ g p) = weight p) :
    (∑ p ∈ xs.toFinset, weight p) / (Fintype.card G : K) =
      ∑ p ∈ diagramRepresentatives ρ xs, weight p / symmetryFactor ρ p := by
  rw [← biUnion_diagramRepresentatives ρ xs closed,
    Finset.sum_biUnion (pairwiseDisjoint_diagramRepresentatives ρ xs), Finset.sum_div]
  exact Finset.sum_congr rfl fun p hp =>
    diagram_weight ρ p weight (hw p (representative_mem ρ xs hp))

end QFT.Wick
