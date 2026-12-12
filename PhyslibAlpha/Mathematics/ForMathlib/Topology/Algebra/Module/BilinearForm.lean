/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UniformSpace.Matrix

/-!

# Nondegeneracy of the bilinear form of a map into the dual

A continuous linear map into the dual and its bilinear form: injectivity, nondegeneracy and
invertibility.

## i. Overview

A continuous linear map `L : E →L[𝕜] E →L[𝕜] 𝕜` gives the bilinear form
`ContinuousLinearMap.toBilinForm L`. The form is left-separating exactly when `L` is injective,
since both say that no nonzero vector is annihilated by `L`. This connects the two ways a Hessian
or a metric is presented, as a map into the dual space and as a bilinear form. In finite
dimensions an injective map into the dual is invertible. Hence the musical isomorphism of a
nondegenerate metric and in particular of a Riemannian metric is invertible.

## ii. Key results

- `ContinuousLinearMap.ker_toBilinForm` : the kernel of the bilinear form is the kernel of the map.
- `ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective` : the form is left-separating
  exactly when the map is injective.
- `ContinuousLinearMap.isInvertible_of_injective` : in finite dimensions an injective map into the
  dual is invertible.
- `ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm` : in finite dimensions a map
  into the dual is invertible exactly when its bilinear form is nondegenerate.
- `ContinuousLinearMap.isInvertible_of_pos` : a map into the dual that is positive on nonzero
  diagonal vectors is invertible.

## iii. Table of contents

- A. Nondegeneracy of the bilinear form of a map into the dual

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Topology.Algebra.Module.BilinearForm`.

-/

/-! ## A. Nondegeneracy of the bilinear form of a map into the dual -/

public section

open scoped Matrix

section

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The kernel of the bilinear form of a continuous linear map into the dual space is the kernel of
the map. -/
theorem _root_.ContinuousLinearMap.ker_toBilinForm (L : E →L[𝕜] E →L[𝕜] 𝕜) :
    LinearMap.ker L.toBilinForm = L.ker := by
  ext x
  simp [LinearMap.ext_iff, ContinuousLinearMap.ext_iff]

/-- The bilinear form of a continuous linear map into the dual space is left-separating exactly
when the map is injective. -/
theorem _root_.ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective
    (L : E →L[𝕜] E →L[𝕜] 𝕜) :
    L.toBilinForm.SeparatingLeft ↔ Function.Injective L := by
  rw [LinearMap.separatingLeft_iff_ker_eq_bot, L.ker_toBilinForm]
  exact LinearMap.ker_eq_bot

end

section FiniteDimensional

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] {L : E →L[𝕜] E →L[𝕜] 𝕜}

/-- In finite dimensions an injective continuous linear map into the dual is invertible: injectivity
makes it a linear equivalence onto its range, and the dual has the same finite dimension as the
space, so that range is everything. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_injective
    (hinj : Function.Injective L) : L.IsInvertible :=
  ⟨((L : E →ₗ[𝕜] E →L[𝕜] 𝕜).linearEquivOfInjective hinj
    ContinuousLinearMap.dual_finrank_eq.symm).toContinuousLinearEquiv, rfl⟩

/-- In finite dimensions, a continuous linear map into the dual whose bilinear form is
left-separating is invertible. This is the musical isomorphism of a nondegenerate metric. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_separatingLeft
    (hsep : L.toBilinForm.SeparatingLeft) : L.IsInvertible :=
  ContinuousLinearMap.isInvertible_of_injective
    ((L.separatingLeft_toBilinForm_iff_injective).1 hsep)

/-- In finite dimensions, a continuous linear map into the dual is invertible exactly when its
bilinear form is left-separating. -/
theorem _root_.ContinuousLinearMap.isInvertible_iff_separatingLeft :
    L.IsInvertible ↔ L.toBilinForm.SeparatingLeft :=
  ⟨fun h ↦ L.separatingLeft_toBilinForm_iff_injective.2 h.injective,
    ContinuousLinearMap.isInvertible_of_separatingLeft⟩

/-- In finite dimensions, a continuous linear map into the dual is invertible exactly when its
bilinear form is nondegenerate. -/
theorem _root_.ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm :
    L.IsInvertible ↔ L.toBilinForm.Nondegenerate :=
  L.isInvertible_iff_separatingLeft.trans ⟨.ofSeparatingLeft, And.left⟩

end FiniteDimensional

/-- In finite dimensions, a continuous linear map into the dual that is positive on nonzero
diagonal vectors is invertible. This is the musical isomorphism of a Riemannian metric. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_pos
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module ℝ E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < L v v) : L.IsInvertible :=
  ContinuousLinearMap.isInvertible_of_separatingLeft fun v hv ↦ by
    by_contra hv0
    exact (hpos v hv0).ne' (hv v)

end
