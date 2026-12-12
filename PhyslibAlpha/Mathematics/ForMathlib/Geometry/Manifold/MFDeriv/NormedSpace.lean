/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart

/-!

# Derivatives of vector-valued functions on a manifold

The two derivatives `mfderiv` and `mvfderiv` of a function from a manifold to a normed space.

## i. Overview

For a function `g` from a manifold to a normed space `F`, Mathlib has two derivatives at `x`. The
derivative `mfderiv I 𝓘(𝕜, F) g x` takes values in the tangent space `TangentSpace 𝓘(𝕜, F) (g x)`
and `mvfderiv I g x` takes values in `F` itself. They differ by the canonical identification of the
tangent space with `F`. In coordinates `mvfderiv` is the derivative of the coordinate expression
within the extended chart target.

## ii. Key results

- `NormedSpace.fromTangentSpace_apply` : the canonical tangent-space identification preserves the
  underlying vector.
- `NormedSpace.fromTangentSpace_symm_apply` : so does its inverse.
- `mvfderiv_apply_eq_mfderiv_apply` : `mvfderiv` agrees with `mfderiv` under that identification.
- `mvfderiv_eq_fderivWithin_extChartAt_target` : `mvfderiv` is the derivative of the coordinate
  expression.

## iii. Table of contents

- A. Derivatives of vector-valued functions on a manifold

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.NormedSpace`.

-/

/-! ## A. Derivatives of vector-valued functions on a manifold -/

public section

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The canonical model-space tangent identification preserves the underlying vector.
Use this equation explicitly: automatic simplification can change an equality's codomain
from the tangent fibre to the model, whose normed-space instances are distinct. -/
theorem _root_.NormedSpace.fromTangentSpace_apply (x : E) (v : TangentSpace 𝓘(𝕜, E) x) :
    NormedSpace.fromTangentSpace (𝕜 := 𝕜) x v = v := rfl

/-- The inverse of the canonical model-space tangent identification preserves the underlying
vector. -/
theorem _root_.NormedSpace.fromTangentSpace_symm_apply (x : E) (v : E) :
    (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm v = v := rfl

/-- For a normed vector-space target, evaluating `mvfderiv` agrees with evaluating
`mfderiv` under the canonical tangent-space identification. -/
@[simp] theorem _root_.mvfderiv_apply_eq_mfderiv_apply
    (f : M → F) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = mfderiv I 𝓘(𝕜, F) f x v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- The derivative at `x` of a vector-valued map differentiable at `x` is the derivative within the
extended chart target of its coordinate expression. -/
theorem mvfderiv_eq_fderivWithin_extChartAt_target {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) :
    mvfderiv I f x = fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target
      (extChartAt I x x) := by
  rw [hf.mvfderiv, fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
    I.uniqueDiffWithinAt_image (hf.differentiableWithinAt_writtenInExtChartAt.mono
      (extChartAt_target_subset_range x)), writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp]
