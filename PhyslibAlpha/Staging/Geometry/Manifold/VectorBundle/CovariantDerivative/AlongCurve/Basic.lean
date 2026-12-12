module

public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Staging.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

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
