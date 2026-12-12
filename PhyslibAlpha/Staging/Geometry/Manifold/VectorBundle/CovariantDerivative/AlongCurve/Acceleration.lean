module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.Tangent.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorField.Regularity

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Basic

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (γ : 𝕜 → M)

/-- The **covariant acceleration** `D_t γ'` of the curve `γ` within the parameter set `s`: the
derivative along `γ`, for the connection `cov`, of the velocity field of `γ` within `s`.  It
inherits the junk values of `CovariantDerivative.alongCurveWithin` where the curve is not
differentiable or `s` does not have unique derivatives. -/

def accelerationWithin (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  alongCurveWithin cov γ (curveVelocityWithin I γ s) s t

end Basic

section Germ

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {γ η : 𝕜 → M} {t : 𝕜}

end Germ

section Chart

variable [IsManifold I 2 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (γ : 𝕜 → M)

end Chart

end CovariantDerivative
