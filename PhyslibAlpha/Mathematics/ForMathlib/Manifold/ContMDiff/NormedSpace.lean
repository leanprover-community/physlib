/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inversion of a `C^n` family of continuous linear maps on a manifold

Pointwise inversion (`ContinuousLinearMap.inverse`) of a `C^n` family `A : M → F →L[𝕜] F'` of
continuous linear maps, with `F` complete, is `C^n` wherever the family is invertible; within a
set and at a point only invertibility at the base point is assumed.

## i. Overview

This is the
manifold-parameter form of `ContDiffWithinAt.clm_inverse`.

## ii. Key results

* `ContMDiffWithinAt.clm_inverse`, `ContMDiffAt.clm_inverse`, `ContMDiffOn.clm_inverse`,
  `ContMDiff.clm_inverse`.

## iii. Table of contents

- A. Inversion of a family of continuous linear maps

## iv. References

* `Mathlib.Geometry.Manifold.ContMDiff.NormedSpace`
-/

public section

open Set ChartedSpace
open scoped Topology Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {s : Set M} {x : M} {n : WithTop ℕ∞}

/-!
## A. Inversion of a family of continuous linear maps
-/

/-- Pointwise inversion of a `C^n` family of continuous linear maps is `C^n` within a set, at a
point where the family is invertible. Only invertibility at the base point is assumed. This is the
manifold-parameter form of `ContDiffWithinAt.clm_inverse`. -/
lemma ContMDiffWithinAt.clm_inverse [CompleteSpace F] {A : M → F →L[𝕜] F'}
    (hA : ContMDiffWithinAt I 𝓘(𝕜, F →L[𝕜] F') n A s x) (hinv : (A x).IsInvertible) :
    ContMDiffWithinAt I 𝓘(𝕜, F' →L[𝕜] F) n (fun y ↦ ContinuousLinearMap.inverse (A y)) s x :=
  hinv.contDiffAt_map_inverse.comp_contMDiffWithinAt hA

/-- Pointwise inversion of a `C^n` family of continuous linear maps, invertible at the base point,
is `C^n` at that point. -/
lemma ContMDiffAt.clm_inverse [CompleteSpace F] {A : M → F →L[𝕜] F'}
    (hA : ContMDiffAt I 𝓘(𝕜, F →L[𝕜] F') n A x) (hinv : (A x).IsInvertible) :
    ContMDiffAt I 𝓘(𝕜, F' →L[𝕜] F) n (fun y ↦ ContinuousLinearMap.inverse (A y)) x :=
  hinv.contDiffAt_map_inverse.comp_contMDiffAt hA

/-- Pointwise inversion of a `C^n` family of continuous linear maps, invertible on a set, is `C^n`
on that set. -/
lemma ContMDiffOn.clm_inverse [CompleteSpace F] {A : M → F →L[𝕜] F'}
    (hA : ContMDiffOn I 𝓘(𝕜, F →L[𝕜] F') n A s) (hinv : ∀ x ∈ s, (A x).IsInvertible) :
    ContMDiffOn I 𝓘(𝕜, F' →L[𝕜] F) n (fun y ↦ ContinuousLinearMap.inverse (A y)) s :=
  fun x hx ↦ (hA x hx).clm_inverse (hinv x hx)

/-- Pointwise inversion of a `C^n` family of everywhere-invertible continuous linear maps
is `C^n`. -/
lemma ContMDiff.clm_inverse [CompleteSpace F] {A : M → F →L[𝕜] F'}
    (hA : ContMDiff I 𝓘(𝕜, F →L[𝕜] F') n A) (hinv : ∀ x, (A x).IsInvertible) :
    ContMDiff I 𝓘(𝕜, F' →L[𝕜] F) n fun y ↦ ContinuousLinearMap.inverse (A y) :=
  fun x ↦ (hA x).clm_inverse (hinv x)
