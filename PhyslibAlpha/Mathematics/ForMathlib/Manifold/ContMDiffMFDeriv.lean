/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn, Michael Rothgang, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Differentiable directional derivatives

## i. Overview

Along a differentiable field, or a differentiable family of tangent vectors, the directional
derivative `x ↦ df_x (X x)` of a `C²` function into a normed space is differentiable: the tangent
map of a `C²` function is `C¹` (`ContMDiffAt.contMDiffAt_tangentMap`).

## ii. Key results

* `ContMDiffAt.mdifferentiableAt_mvfderiv`, `ContMDiffAt.mdifferentiableAt_mvfderiv_comp`: the
  directional derivative of a `C²` function along a differentiable field is differentiable.

## iii. Table of contents

- A. Differentiable directional derivatives

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiffMFDeriv`
-/

/-!
## A. Differentiable directional derivatives
-/

public section
open Set Function Filter ChartedSpace IsManifold Bundle
open scoped Topology Manifold Bundle ContDiff

/-- A positive order of differentiability at a point gives a neighbourhood on which
the derivative exists. First order manifold structures suffice. -/
lemma ContMDiffAt.eventually_mdifferentiableAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {f : M → N} {x : M} {n : ℕ∞ω} (hf : ContMDiffAt I J n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y := by
  obtain ⟨s, hs, hfs⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp (hf.of_le hn)
  filter_upwards [interior_mem_nhds.mpr hs] with y hy
  have h := (hfs y (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  exact h.mdifferentiableAt one_ne_zero

section DirectionalDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : M → F} {X : Π x : M, TangentSpace I x} {x : M}

/-- A directional derivative of a `C²` function is differentiable along a differentiable field. -/
lemma ContMDiffAt.mdifferentiableAt_mvfderiv (hf : CMDiffAt 2 f x)
    (hX : MDiffAt (T% X) x) : MDiffAt (fun y ↦ d% f y (X y)) x := by
  -- Named, so that the proof does not depend on the order of Mathlib's `IsManifold` instances.
  have : IsManifold 𝓘(𝕜, F) 1 F := instIsManifoldModelSpace
  have hf' : CMDiffAt 2 f (X x : TangentBundle I M).proj := hf
  have hT := (hf'.contMDiffAt_tangentMap (m := 1) (by norm_num)).mdifferentiableAt
    one_ne_zero
  obtain ⟨_, h⟩ := (mdifferentiableAt_totalSpace _ _).mp (hT.comp x hX)
  convert h using 1
  simp
  rfl

/-- A directional derivative of a `C²` function along a differentiable family `g` of tangent
vectors, for instance a vector field along a curve, is differentiable: the tangent map of a `C²`
function is `C¹`. -/
lemma ContMDiffAt.mdifferentiableAt_mvfderiv_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {g : N → TangentBundle I M} {z : N}
    (hf : CMDiffAt 2 f (g z).proj) (hg : MDifferentiableAt J I.tangent g z) :
    MDifferentiableAt J 𝓘(𝕜, F) (fun y ↦ d% f (g y).proj (g y).2) z := by
  have hT := (hf.contMDiffAt_tangentMap (m := 1) (by norm_num)).mdifferentiableAt
    one_ne_zero
  obtain ⟨_, h⟩ := (mdifferentiableAt_totalSpace _ _).mp (hT.comp z hg)
  convert h using 1
  simp
  rfl

end DirectionalDerivative
