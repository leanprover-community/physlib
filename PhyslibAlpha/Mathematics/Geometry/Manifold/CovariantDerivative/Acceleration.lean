/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CovariantDerivative.LocalFrame
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.SectionAlongMap
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Riemannian
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart

/-!

# Covariant acceleration and geodesics

The covariant derivative of a tangent field along a curve, the covariant acceleration of a curve
and geodesics.

## i. Overview

The covariant derivative of a tangent field `V` along a curve `γ` is computed in a moving chart.
At a parameter `t` the curve and the field are read in the tangent-bundle trivialization of the
chart centred at the current point `γ t`. With coordinate readings `u` and `v` and the Christoffel
map `Γ` of the connection in that frame, the derivative is `v' + Γ(v, u')`.

The covariant acceleration `D_t γ'` of a curve is the covariant derivative of its velocity field
`Manifold.curveVelocityWithin` along the curve. A curve in a Riemannian manifold is a geodesic when
its covariant acceleration for the Levi-Civita connection vanishes, so that its velocity is
parallel along it. All derivatives are taken within a parameter set `s`. The unrestricted case is
`s = Set.univ`.

## ii. Key results

- `CovariantDerivative.alongCurveInChartWithin` : the moving-chart coordinate formula
  `v' + Γ(v, u')`.
- `CovariantDerivative.alongCurveWithin` : the covariant derivative of a tangent field along a
  curve.
- `CovariantDerivative.accelerationWithin` : the covariant acceleration `D_t γ'` of a curve.
- `CovariantDerivative.accelerationWithin_univ_eq` : in the chart at the current point the
  covariant acceleration is `a + Γ(v, v)`, with `a` the derivative of the velocity there.
- `Manifold.IsGeodesicCurveOn` : a `C²` curve whose covariant acceleration for the Levi-Civita
  connection vanishes.

## iii. Table of contents

- A. A moving-chart formula for covariant differentiation along a curve
- B. The covariant acceleration of a curve
- C. Geodesics of a Riemannian manifold

## iv. References

- Adapted from the Tau Ceti library,
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic`,
  `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration` and
  `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic`.

-/

/-! ## A. A moving-chart formula for covariant differentiation along a curve -/

@[expose] public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace CovariantDerivative

open Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (γ : 𝕜 → M) (V : ∀ t, TangentSpace I (γ t))

/-- The moving-chart coordinate formula for `V` along `γ` in the chart centred at `x`, taken
within the parameter set `s`: `v' + Γ(v, u')`, where `u = extChartAt I x ∘ γ` and
`v = sectionCoord 𝕜 γ V x` are the coordinate readings of the curve and the field, their
derivatives are taken within `s`, and `Γ` is the Christoffel map of `cov` in the local frame of
the fixed basis `Module.finBasis 𝕜 E`.  Its chart independence and agreement with an ambient
derivative are established for fields pulled back from ambient vector fields by
`CovariantDerivative.symmL_alongCurveInChartWithin_pullback`; they remain open here for a general
section along the curve.  When the coordinate readings are not differentiable within `s` at `t`,
`UniqueDiffWithinAt 𝕜 s t` fails,
or `γ` does not stay in `(trivializationAt E (TangentSpace I) x).baseSet` near `t` within `s`, its
components may carry their junk value `0`. -/
def alongCurveInChartWithin (s : Set 𝕜) (x : M) (t : 𝕜) : E :=
  derivWithin (sectionCoord 𝕜 (F := E) γ V x) s t +
    christoffelMap (Module.finBasis 𝕜 E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) (γ t)
        (sectionCoord 𝕜 (F := E) γ V x t) (derivWithin (extChartAt I x ∘ γ) s t)

/-- The moving-chart candidate for the covariant derivative of `V` along `γ` within the parameter
set `s`, transported from the model space to `TangentSpace I (γ t)`.  Its identification with the
ambient covariant derivative is established for pulled-back fields by
`CovariantDerivative.alongCurveWithin_pullback`; it remains open here for a general section along
the curve.  It inherits the junk values of `alongCurveInChartWithin`.  The Christoffel map is read
in the local frame of the fixed basis `Module.finBasis 𝕜 E`. -/
def alongCurveWithin (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
    (alongCurveInChartWithin cov γ V s (γ t) t)

end CovariantDerivative

end
end

/-! ## B. The covariant acceleration of a curve -/

@[expose] public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Basic

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (γ : 𝕜 → M)

/-- The covariant acceleration `D_t γ'` of the curve `γ` within the parameter set `s`: the
derivative along `γ`, for the connection `cov`, of the velocity field of `γ` within `s`.  It
inherits the junk values of `CovariantDerivative.alongCurveWithin` where the curve is not
differentiable or `s` does not have unique derivatives. -/
def accelerationWithin (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  alongCurveWithin cov γ (curveVelocityWithin I γ s) s t

variable {cov γ} in
/-- The covariant acceleration in the chart at the current point. Let `γ` be differentiable at `t`
with velocity `v` there, and let the velocity read in the trivialization at `γ t` have derivative
`a` at `t`. The covariant acceleration of `γ` at `t` is then `a + Γ(v, v)`, where `Γ` is the
Christoffel map of the connection in that trivialization. -/
theorem accelerationWithin_univ_eq {γ : 𝕜 → M} {t : 𝕜} (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t)
    {a : E}
    (ha : HasDerivAt (sectionCoord 𝕜 (F := E) γ (curveVelocityWithin I γ univ) (γ t)) a t) :
    accelerationWithin cov γ univ t =
      a + christoffelMap (Module.finBasis 𝕜 E)
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) (γ t)).baseSet))
        (γ t) (curveVelocityWithin I γ univ t) (curveVelocityWithin I γ univ t) := by
  have hv : curveVelocityWithin I γ univ t = mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜) := by
    simp only [curveVelocityWithin, mfderivWithin_univ]
  have e : ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜)) :
      𝕜 →L[𝕜] TangentSpace I (γ t)) = mfderiv 𝓘(𝕜, 𝕜) I γ t :=
    ContinuousLinearMap.ext_ring (one_smul 𝕜 _)
  have hu := hasDerivAt_extChartAt_comp_curve
    ((congrArg (HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t) e).mpr hγ.hasMFDerivAt)
  simp only [accelerationWithin, alongCurveWithin, alongCurveInChartWithin, derivWithin_univ,
    symmL_trivializationAt_self, ha.deriv, hu.deriv, sectionCoord, hv]
  congr 3
  exact continuousLinearMapAt_trivializationAt_self (γ t) _

end Basic

end CovariantDerivative

end
end

/-! ## C. Geodesics of a Riemannian manifold -/

@[expose] public section

open Bundle CovariantDerivative Set
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ}

variable (I γ s) in
/-- A geodesic on a parameter set: a `C²` curve whose covariant acceleration within `s`, taken
for the Levi-Civita connection of the ambient Riemannian bundle instance, vanishes.

The covariant acceleration is `CovariantDerivative.accelerationWithin`, the derivative along the
curve of the velocity `Manifold.curveVelocityWithin`, both taken within `s`. -/
structure IsGeodesicCurveOn : Prop where
  /-- The parameter set has unique derivatives.  Without this the derivatives within `s` are not
  determined by the curve, and the geodesic equation below does not say what it should. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- A geodesic is `C²` on its parameter set, so the two derivatives in its chart equation are
  genuine within-derivatives. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- The geodesic equation: the covariant acceleration vanishes at every parameter of `s`. -/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r = 0

variable {p : M} {v : TangentSpace I p}

end Manifold

end

end
