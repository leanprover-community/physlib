/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!

# Smooth maps into a fixed tangent space

Smoothness of a family of tangent vectors over a fixed base point.

## i. Overview

A map `v` into the model space `E` gives tangent vectors `v p` in the fixed tangent space at a
point `x`. If `v` is `C^n` then so is the resulting map into the tangent bundle. Over its own base
point the tangent coordinate change is the identity, so the fibre coordinate of `v p` is `v p`.

## ii. Key results

- `contMDiff_tangentBundle_mk_constBase` : a smooth family of model-space vectors placed in a fixed
  tangent space is smooth in the tangent bundle.

## iii. Table of contents

- A. Smooth maps into a fixed tangent space

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorField.Regularity`.

-/

/-! ## A. Smooth maps into a fixed tangent space -/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n m : ℕ∞ω}

section TangentBundleInputs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A model-space vector placed in the tangent fiber over a fixed point varies smoothly. -/
theorem contMDiff_tangentBundle_mk_constBase {v : N → E}
    (hv : ContMDiff J 𝓘(𝕜, E) n v) (x : M) :
    ContMDiff J I.tangent n
      (fun p => TotalSpace.mk' E x (v p) : N → TangentBundle I M) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, (hv p).congr_of_eventuallyEq ?_⟩
  filter_upwards with q
  rw [TangentBundle.trivializationAt_apply]
  -- Both fibers are over `x`, so their coordinate change is the identity on the model space.
  change tangentCoordChange I x x x (v q) = v q
  exact tangentCoordChange_self (mem_extChartAt_source x)

end TangentBundleInputs

open Filter
open scoped Topology

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

end
