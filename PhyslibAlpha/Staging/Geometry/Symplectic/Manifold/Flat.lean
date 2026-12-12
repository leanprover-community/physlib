module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import PhyslibAlpha.Staging.Geometry.Symplectic.Manifold.TwoForm
import PhyslibAlpha.Staging.Analysis.Normed.Module.Alternating.Curry
import PhyslibAlpha.Staging.Topology.Algebra.Module.BilinearForm
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Bundle
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Hom
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.ExtDeriv
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Regularity
public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Smooth
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.Trivialization
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorField.Regularity
public import PhyslibAlpha.Staging.Topology.VectorBundle.ContinuousAlternatingMap

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- The **flat map** of a two-form at a point: the contraction `v ↦ ι_v σ = σ(v, ·)`, as a
continuous linear map from the tangent space to its dual. -/

def flat (σ : SmoothTwoForm I M) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  -- The tangent space is the model space `E`, whose norm gives continuous currying.
  ContinuousAlternatingMap.flatL ℝ E ℝ (σ.1 x)

/-- The flat map evaluates as the two-form. -/

@[simp]

theorem flat_apply (σ : SmoothTwoForm I M) (x : M) (v w : TangentSpace I x) :
    σ.flat x v w = SmoothBundleForm.eval₂ σ x v w := by
  rw [SmoothBundleForm.eval₂_apply]
  exact ContinuousAlternatingMap.flatL_apply_apply (E := E) (σ.1 x) v w

/-- The flat map is the continuous form of the algebraic bilinear form of `σ` at a point. -/

theorem toBilinForm_flat (σ : SmoothTwoForm I M) (x : M) :
    (σ.flat x).toBilinForm = σ.bilinFormAt x := by
  ext v w
  simp

/-- In finite dimensions, the flat map of a two-form at a point is invertible exactly when the
form is nondegenerate there. -/

theorem isInvertible_flat_iff [FiniteDimensional ℝ E] {x : M} :
    (σ.flat x).IsInvertible ↔ (σ.bilinFormAt x).Nondegenerate := by
  rw [← toBilinForm_flat]
  exact ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm

/-- In finite dimensions, a two-form is nondegenerate exactly when all its flat maps are
invertible. -/

theorem isNondegenerate_iff_isInvertible_flat [FiniteDimensional ℝ E] :
    σ.IsNondegenerate ↔ ∀ x, (σ.flat x).IsInvertible := by
  rw [isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot]
  -- For the alternating form at `x`, nondegeneracy is triviality of the kernel.
  refine forall_congr' fun x ↦ Iff.symm <| isInvertible_flat_iff.trans ?_
  exact (SmoothForm.isAlt_bilinFormAt σ x).isRefl.nondegenerate_iff_separatingLeft.trans
    LinearMap.separatingLeft_iff_ker_eq_bot

/-- The flat maps of a nondegenerate two-form on a finite-dimensional manifold are invertible. -/

theorem IsNondegenerate.isInvertible_flat [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
    (x : M) : (σ.flat x).IsInvertible :=
  isNondegenerate_iff_isInvertible_flat.1 h x

section SkewPart

local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

variable [FiniteDimensional ℝ E]

end SkewPart

end SmoothTwoForm

end TauCeti
