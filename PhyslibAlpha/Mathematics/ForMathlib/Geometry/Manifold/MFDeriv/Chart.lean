/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!

# Smoothness read in extended charts

Smoothness of maps into a normed space and of chart changes on a boundaryless manifold.

## i. Overview

On a boundaryless manifold a map into a normed space is `C^n` at `x` exactly when its coordinate
expression in the extended chart at `x` is `C^n` at the chart image of `x`. The change of extended
charts is `C^n` at every point of its domain. This is Mathlib's `contDiffWithinAt_ext_coord_change`
with the whole model space as range. These facts let arguments in coordinates use ordinary
smoothness instead of smoothness within the model range. The same holds for any chart of the
maximal atlas. A map that is `C^n` at the preimage of a point `w` of the chart target has a `C^n`
coordinate expression at `w`.

## ii. Key results

- `contMDiffAt_iff_contDiffAt_comp_extChartAt_symm` : a map is `C^n` at `x` exactly when its
  coordinate expression is.
- `ContMDiffAt.contDiffAt_comp_extChartAt_symm` : a `C^n` map has a `C^n` coordinate expression.
- `contDiffAt_ext_coord_change` : the change of extended charts is `C^n`.
- `contMDiffAt_iff_contDiffAt_comp_extend_symm` : a map is `C^n` at `x` exactly when its
  coordinate expression in a chart of the maximal atlas is.
- `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target` : a `C^n` map has a `C^n`
  coordinate expression at every point of the chart target where it is `C^n`.

## iii. Table of contents

- A. Smoothness read in extended charts
- B. Smoothness through the inverse chart

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic`.

-/

/-! ## A. Smoothness read in extended charts -/

public section

open Set
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x y : M}

section Boundaryless

variable [I.Boundaryless] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M}

omit [IsManifold I 1 M] in
/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in the preferred extended chart at `x` is `C^n` at the chart image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞} :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔
      ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

omit [IsManifold I 1 M] in
/-- On a boundaryless manifold, a map into a normed space which is `C^n` at `x` has a `C^n`
coordinate expression in the preferred extended chart at `x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hf

end Boundaryless

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

section InteriorCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' n N]

/-- On a boundaryless manifold, the change of extended charts from `x'` to `x` is `C^n` at every
point of its domain. This is Mathlib's `contDiffWithinAt_ext_coord_change` with the model range
the whole space. -/
theorem contDiffAt_ext_coord_change [I.Boundaryless] (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm ≫ extChartAt I x).source) :
    ContDiffAt 𝕜 n (extChartAt I x ∘ (extChartAt I x').symm) y := by
  have h := contDiffWithinAt_ext_coord_change (n := n) x x' hy
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

end InteriorCharts

/-!

## B. Smoothness through the inverse chart

-/

noncomputable section

open scoped ContDiff Manifold Topology

section

open Set

open scoped Manifold Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

section Boundaryless

variable [I.Boundaryless]

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M}

/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in a chart of the `C^n` maximal atlas containing `x` is `C^n` at the chart
image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extend_symm {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔ ContDiffAt 𝕜 n (f ∘ (e.extend I).symm) (e.extend I x) := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas he hx,
    preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless `C^n` manifold, a map into a normed space which is `C^n` at the preimage
`(extChartAt I x).symm w` of a point `w` of the chart target, read in the extended chart at `x`, is
`C^n` at `w`, not only at the chart image of `x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target {n : WithTop ℕ∞}
    [IsManifold I n M] {w : E} (hf : ContMDiffAt I 𝓘(𝕜, F) n f ((extChartAt I x).symm w))
    (hw : w ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) w := by
  have hsrc := extChartAt_source I x ▸ (extChartAt I x).map_target hw
  have h := (contMDiffAt_iff_contDiffAt_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas x) hsrc).1 hf
  rwa [← extChartAt, (extChartAt I x).right_inv hw] at h

end NormedTarget

end Boundaryless

end NontriviallyNormedField

end

end
