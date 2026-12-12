/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!

# Smoothness of families of maps into a manifold

A family of maps into a manifold that is jointly smooth has differentiable slices.

## i. Overview

A family `F : E₁ → E₂ → M` is jointly `C^n` at `(x, y)` when the uncurried map on `E₁ × E₂` is
`C^n` there. With `n ≠ 0` the slice `F x` is then differentiable at `y`. Joint smoothness at a
point also holds at all nearby points. Hence near a point whose value lies in the source of an
extended chart every slice is differentiable and every value stays in that source.

## ii. Key results

- `ContMDiffAt.mdifferentiableAt_slice_right` : A jointly `C^n` family with `n ≠ 0` has
  differentiable slices.
- `eventually_mdifferentiableAt_mem_extChartAt_source` : Near a point of joint smoothness the
  slices are differentiable and the values stay in a given chart source.

## iii. Table of contents

- A. Smoothness of maps of products

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.ContMDiff.Prod`.

-/

@[expose] public section

/-!

## A. Smoothness of maps of products

-/

noncomputable section

open scoped ContDiff Manifold Topology

section

open Set Filter

open scoped ContDiff Manifold Topology

variable {𝕜 E₁ E₂ E' H' M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞} {f : E₁ × E₂ → M} {s : Set (E₁ × E₂)}

/-- A family `F` of maps which is jointly `C^n`, `n ≠ 0`, at `(x, y)` has its slice `F x`
differentiable at `y`. -/
theorem ContMDiffAt.mdifferentiableAt_slice_right {F : E₁ → E₂ → M} {x : E₁} {y : E₂}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) (x, y)) (hn : n ≠ 0) :
    MDifferentiableAt 𝓘(𝕜, E₂) I' (F x) y :=
  (hF.comp y (contDiff_prodMk_right x).contMDiff.contMDiffAt).mdifferentiableAt hn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H' (X × Y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- If a family `F : E₁ → E₂ → M` is jointly `C^n` at `z₀` with `n ≠ 0`, and `F z₀.1 z₀.2` lies in
the source of an extended chart, then for every `z` near `z₀` the slice `F z.1` is differentiable
at `z.2` and `F z.1 z.2` lies in that source. -/
theorem eventually_mdifferentiableAt_mem_extChartAt_source [IsManifold I' 1 M]
    {F : E₁ → E₂ → M} {z₀ : E₁ × E₂} {x₀ : M}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) z₀) (hn : n ≠ 0)
    (hsrc : F z₀.1 z₀.2 ∈ (extChartAt I' x₀).source) :
    ∀ᶠ z in 𝓝 z₀,
      MDifferentiableAt 𝓘(𝕜, E₂) I' (F z.1) z.2 ∧ F z.1 z.2 ∈ (extChartAt I' x₀).source := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (hF.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)),
    hF.continuousAt.eventually (extChartAt_source_mem_nhds' hsrc)] with z hz hz'
  exact ⟨hz.mdifferentiableAt_slice_right one_ne_zero, hz'⟩

end

end
