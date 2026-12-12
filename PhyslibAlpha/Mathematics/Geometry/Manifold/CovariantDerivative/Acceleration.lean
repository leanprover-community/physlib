/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.LocalFrame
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
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField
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

# Acceleration

## i. Overview

This file constructs a moving-chart candidate for the covariant derivative of a tangent field
along a curve.  At a parameter `t`, both the curve and the field are read in the tangent-bundle
trivialization coming from the chart centred at the current point `γ t`.  If `u` and `v` are those
coordinate readings and `Γ` is the Christoffel map of the connection in that frame, the defining
formula is

The *covariant acceleration* of a curve `γ` for a connection `∇` on the tangent bundle is the
covariant derivative of its velocity field along `γ`, `D_t γ'`.  It is the along-curve derivative
`CovariantDerivative.alongCurveWithin` of `AlongCurve/Basic.lean` specialised to the velocity
field `TauCeti.Manifold.curveVelocityWithin`, both taken within a parameter set `s`; the
unrestricted acceleration is the `s = Set.univ` case.  Geodesics are the curves whose covariant
acceleration for the Levi-Civita connection vanishes, and the first variation formula for the
energy integrates the inner product of the acceleration with the variation field.

A curve in a Riemannian manifold is a geodesic when its velocity is parallel along it: its
covariant acceleration `D_t γ'`, taken for the Levi-Civita connection of the manifold's Riemannian
bundle instance, vanishes.  This file introduces that predicate, carrying the parameter set on
which it is asserted, and identifies it with the classical second-order geodesic ODE in a chart.

## ii. Key results

TODO

## iii. Table of contents

- A. A moving-chart formula for covariant differentiation along a curve
- B. The covariant acceleration of a curve
- C. Geodesics of a Riemannian manifold

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic`, `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration`, `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic`).

-/

/-! ## A. A moving-chart formula for covariant differentiation along a curve -/

public section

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

variable (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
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

public section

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

end
end

/-! ## C. Geodesics of a Riemannian manifold -/

public section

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
/-- **A geodesic on a parameter set**: a `C²` curve whose covariant acceleration within `s`, taken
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
  /-- **The geodesic equation**: the covariant acceleration vanishes at every parameter of `s`. -/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r = 0

variable {p : M} {v : TangentSpace I p}

end Manifold

end

end
