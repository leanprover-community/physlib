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

# Regularity of tangent-bundle-valued maps and directional derivatives

## i. Overview

This file records reusable regularity facts for maps into a tangent bundle and for applying the
manifold differential of a function to tangent vectors whose base point varies.

## ii. Key results

TODO

## iii. Table of contents

- A. Regularity of tangent-bundle-valued maps and directional derivatives

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.VectorField.Regularity`).

-/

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

section Partial

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

end Partial

namespace VectorField

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

end VectorField

open Filter
open scoped Topology

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

section ChartDirectionalDerivatives

open VectorField

end ChartDirectionalDerivatives

end

section DirectionalDerivative

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

end DirectionalDerivative

section ChartVelocity

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

end ChartVelocity
