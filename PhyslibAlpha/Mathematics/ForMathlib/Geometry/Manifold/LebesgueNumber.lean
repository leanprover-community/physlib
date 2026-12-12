/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!

# Lebesgue numbers for chart covers

A map from a pseudo-metric space that is continuous along a compact set sends small balls around
the points of that set into single extended chart sources.

## i. Overview

Mathlib's `lebesgue_number_lemma_of_metric` gives a Lebesgue number for an open cover of a compact
set in a pseudo-metric space. The first section states the version for a cover by neighbourhoods,
which need not be open. The second section applies it to the preimages of the extended chart
sources under a map `γ` continuous along a compact set `K`. This gives a `δ > 0` such that the
points at distance less than `δ` from any point of `K` are sent into one extended chart source.
For a curve this splits a compact parameter interval into pieces that each stay in one chart.

## ii. Key results

- `lebesgue_number_lemma_of_metric_of_mem_nhds` : A Lebesgue number for a cover of a compact set
  by neighbourhoods.
- `IsCompact.exists_forall_dist_lt_mem_extChartAt_source` : A Lebesgue number for the extended
  chart sources along a map continuous on a compact set.

## iii. Table of contents

- A. Lebesgue numbers for covers by neighbourhoods
- B. Lebesgue numbers for the charts along a map

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Topology.MetricSpace.Lebesgue` and
  `TauCeti.Geometry.Manifold.ExtChartAt.Lebesgue`.

-/

@[expose] public section

open Metric Set Topology

/-!

## A. Lebesgue numbers for covers by neighbourhoods

-/

/-- A Lebesgue number for a cover by neighbourhoods. -/
theorem lebesgue_number_lemma_of_metric_of_mem_nhds {α : Type*} {ι : Sort*} [PseudoMetricSpace α]
    {s : Set α} {c : ι → Set α} (hs : IsCompact s) (hc : ∀ x ∈ s, ∃ i, c i ∈ 𝓝 x) :
    ∃ δ > 0, ∀ x ∈ s, ∃ i, ball x δ ⊆ c i := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hs (c := fun i ↦ interior (c i))
    (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.2 <| (hc x hx).imp fun _ ↦ mem_interior_iff_mem_nhds.2
  exact ⟨δ, hδ, fun x hx ↦ (h x hx).imp fun _ hi ↦ hi.trans interior_subset⟩

/-!

## B. Lebesgue numbers for the charts along a map

-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A Lebesgue number for the charts along a map. A map `γ` from a pseudo-metric space,
continuous at every point of a compact set `K`, has a `δ > 0` such that, around every point of
`K`, it sends all points at distance less than `δ` into one extended chart source. -/
theorem IsCompact.exists_forall_dist_lt_mem_extChartAt_source {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {γ : X → M} (hγ : ∀ t ∈ K, ContinuousAt γ t) :
    ∃ δ > 0, ∀ t ∈ K, ∃ x₀ : M, ∀ t', dist t' t < δ → γ t' ∈ (extChartAt I x₀).source := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric_of_mem_nhds hK
    (c := fun t ↦ γ ⁻¹' (extChartAt I (γ t)).source) fun t ht ↦
      ⟨t, (hγ t ht).preimage_mem_nhds (extChartAt_source_mem_nhds (γ t))⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := h t ht
  exact ⟨γ i, fun t' ht' ↦ hi (mem_ball.2 ht')⟩
