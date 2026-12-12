module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.Chart.Basic

public section

open Filter Set
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {f : M → ℝ}

namespace IsMIntegralCurve

end IsMIntegralCurve

namespace IsMIntegralCurveOn

/-- **Constancy along an integral curve.** If `f` is differentiable along an integral curve `γ` of
`v` on a preconnected set of times `s`, such as an interval, and `df(v) = 0` along `γ` on `s`, then
`f` is constant along `γ` on `s`. -/

theorem apply_eq_of_mvfderiv_apply_eq_zero {s : Set ℝ} (hγ : IsMIntegralCurveOn γ v s)
    (hs' : IsPreconnected s) (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t ∈ s, mvfderiv I f (γ t) (v (γ t)) = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) := by
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt (f ∘ γ) 0 s u := by
    simpa only [hvf u hu] using TauCeti.Manifold.hasDerivWithinAt_comp_curve (hf u hu) (hγ u hu)
  have hconv : Convex ℝ s := Real.convex_iff_isPreconnected.2 hs'
  simpa [sub_eq_zero] using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ 0) (C := 0) hd (fun _ _ ↦ by simp) ht₀ ht

variable {s : Set ℝ} {c a b : ℝ}

end IsMIntegralCurveOn
