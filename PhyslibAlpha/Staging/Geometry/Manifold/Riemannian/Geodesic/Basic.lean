module

public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Riemannian
public import PhyslibAlpha.Staging.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Chart.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorField.Regularity

public section

open Bundle CovariantDerivative Set
open scoped Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ}

variable (I γ s) in
/-- **A geodesic on a parameter set**: a `C²` curve whose covariant acceleration within `s`, taken
for the Levi-Civita connection of the ambient Riemannian bundle instance, vanishes.

The covariant acceleration is `CovariantDerivative.accelerationWithin`, the derivative along the
curve of the velocity `TauCeti.Manifold.curveVelocityWithin`, both taken within `s`. -/

structure IsGeodesicCurveOn : Prop where
  /-- The parameter set has unique derivatives.  Without this the derivatives within `s` are not
  determined by the curve, and the geodesic equation below does not say what it should. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- A geodesic is `C²` on its parameter set, so the two derivatives in its chart equation are
  genuine within-derivatives. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- **The geodesic equation**: the covariant acceleration vanishes at every parameter of `s`. -/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r = 0

variable {p : M} {v : TangentSpace I p}

end TauCeti.Manifold

end
