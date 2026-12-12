/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.Defs

/-!

# Finite-dimensional topological vector spaces

## i. Overview

The linear-map conversion API preserves composition and recovers a continuous linear map after
forgetting continuity. `LinearMap.toContinuousLinearMap_coe` only needs finite dimension on the
source. `LinearMap.toContinuousLinearMap_comp` needs finite dimension on the source and
intermediate space; the target may be any topological vector space.
`Module.End.toContinuousLinearMap_apply` identifies the values of an endomorphism and its
continuous version.

## ii. Key results

TODO

## iii. Table of contents

- A. Finite-dimensional topological vector spaces

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Topology.Algebra.Module.FiniteDimension`).

-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]

/-- In finite dimensions the continuous dual `E →L[𝕜] 𝕜` has the same dimension as `E`: every
linear functional on a finite-dimensional Hausdorff topological vector space is continuous, so
the continuous dual coincides with the algebraic one. -/
theorem dual_finrank_eq : Module.finrank 𝕜 (E →L[𝕜] 𝕜) = Module.finrank 𝕜 E := by
  rw [← LinearEquiv.finrank_eq
    (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] E →L[𝕜] 𝕜)]
  exact Subspace.dual_finrank_eq

end ContinuousLinearMap

