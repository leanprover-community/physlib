/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic

/-!

# Coordinates of vector-bundle sections along maps

A section along a map read in a fixed trivialization as a map into the model fibre.

## i. Overview

A section `W` of a vector bundle along a map `γ : N → M` assigns to each `t` a vector in the fibre
over `γ t`. Reading it in the trivialization centred at a fixed point gives the map `sectionCoord`
from `N` into the model fibre. This permits manifold differentiation of the section, in particular
covariant differentiation of tangent fields along maps.

## ii. Key results

- `Manifold.sectionCoord` : the model-fibre reading of a section along a map.

## iii. Table of contents

- A. Coordinates of vector-bundle sections along maps

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic`.

-/

/-! ## A. Coordinates of vector-bundle sections along maps -/

@[expose] public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {N : Type*} (γ : N → M) (W : ∀ t, V (γ t))

variable (𝕜) in
/-- The model-fibre reading of a section `W` along `γ` in the vector-bundle trivialization
centred at `x`. The continuous linear map is defined everywhere, carrying Mathlib's junk value
`0` at parameters with `γ t` outside `(trivializationAt F V x).baseSet`. -/
def sectionCoord (x : M) (t : N) : F :=
  (trivializationAt F V x).continuousLinearMapAt 𝕜 (γ t) (W t)

variable
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [ContMDiffVectorBundle 1 F V I]

end Manifold
