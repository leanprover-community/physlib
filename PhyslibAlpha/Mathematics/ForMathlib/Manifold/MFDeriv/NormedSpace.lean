/-
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiff.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.Basic

/-!
# Inversion of a differentiable family of continuous linear maps on a manifold

Pointwise inversion of a differentiable family `A : M → F₁ →L[𝕜] F₂` of continuous linear maps,
with `F₁` complete, is differentiable wherever the family is invertible; within a set and at a
point only invertibility at the base point is assumed.

## i. Overview

This is the differentiability analogue of
`ContMDiffWithinAt.clm_inverse`.

## ii. Key results

* `MDifferentiableWithinAt.clm_inverse`, `MDifferentiableAt.clm_inverse`,
  `MDifferentiableOn.clm_inverse`, `MDifferentiable.clm_inverse`.

## iii. Table of contents

- A. Inversion of a family of continuous linear maps

## iv. References

* `Mathlib.Geometry.Manifold.MFDeriv.NormedSpace`
-/

public section

open Set ChartedSpace IsManifold
open scoped Topology Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {F₂ : Type*} [NormedAddCommGroup F₂]
  [NormedSpace 𝕜 F₂]

/-!
## A. Inversion of a family of continuous linear maps
-/

/-- Pointwise inversion of a differentiable family of continuous linear maps is differentiable
within a set, at a point where the family is invertible. Only invertibility at the base point is
assumed. This is the differentiability analogue of `ContMDiffWithinAt.clm_inverse`. -/
lemma MDifferentiableWithinAt.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂} {s : Set M}
    {x : M} (hA : MDiffAt[s] A x) (hinv : (A x).IsInvertible) :
    MDiffAt[s] (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) x :=
  DifferentiableAt.comp_mdifferentiableWithinAt
    ((hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero) hA

/-- Pointwise inversion of a differentiable family of continuous linear maps, invertible at the
base point, is differentiable at that point. -/
lemma MDifferentiableAt.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂} {x : M}
    (hA : MDiffAt A x) (hinv : (A x).IsInvertible) :
    MDiffAt (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) x :=
  DifferentiableAt.comp_mdifferentiableWithinAt
    ((hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero) hA

/-- Pointwise inversion of a differentiable family of continuous linear maps, invertible on a set,
is differentiable on that set. -/
lemma MDifferentiableOn.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂} {s : Set M}
    (hA : MDiff[s] A) (hinv : ∀ x ∈ s, (A x).IsInvertible) :
    MDiff[s] (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) :=
  fun x hx ↦ (hA x hx).clm_inverse (hinv x hx)

/-- Pointwise inversion of a differentiable family of everywhere-invertible continuous linear maps
is differentiable. -/
lemma MDifferentiable.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂}
    (hA : MDiff A) (hinv : ∀ x, (A x).IsInvertible) :
    MDiff (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) :=
  fun x ↦ (hA x).clm_inverse (hinv x)
