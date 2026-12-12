module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Chart.Basic

public section

open scoped Manifold Topology

namespace TauCeti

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

end TauCeti
