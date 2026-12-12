/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!

# Smoothness of maps into a manifold read in charts

A map from a normed space into a manifold that is `C^n` at a point stays `C^n` there when read in
an extended chart.

## i. Overview

Mathlib characterizes `C^n` maps between manifolds through the chart at the image point. This
file states the version for a map `f : E' → M` from a normed space and an arbitrary extended chart
`extChartAt I a` whose source contains `f t`. The composite `extChartAt I a ∘ f` is then an
ordinary `C^n` map between normed spaces at `t`.

## ii. Key results

- `ContMDiffAt.contDiffAt_extChartAt_comp` : A map into a `C^n` manifold that is `C^n` at `t` is
  `C^n` at `t` read in any extended chart whose source contains its value.

## iii. Table of contents

- A. Smoothness read in charts

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.ContMDiff.Atlas`.

-/

@[expose] public section

/-!

## A. Smoothness read in charts

-/

noncomputable section

open scoped ContDiff Manifold Topology

section

open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

open TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

open Set Filter

open scoped Topology

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map from a normed space into a `C^n` manifold which is `C^n` at `t` is `C^n` at `t` when read
in any extended chart whose source contains its value at `t`. -/
theorem _root_.ContMDiffAt.contDiffAt_extChartAt_comp [IsManifold I n M] {f : E' → M} {t : E'}
    {a : M} (hf : ContMDiffAt 𝓘(𝕜, E') I n f t) (hsrc : f t ∈ (extChartAt I a).source) :
    ContDiffAt 𝕜 n (extChartAt I a ∘ f) t :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp t hf)

end

end
