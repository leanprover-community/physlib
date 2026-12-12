/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Order.Compact
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!

# Mixed derivatives of a parametric map

The parameter velocity of a map `F : 𝕜 × E → F'` and the symmetry of its mixed partial
derivatives.

## i. Overview

For a parametric map `F : 𝕜 × E → F'` the parameter velocity `timeFDeriv F t x` is the derivative
of the parameter curve `s ↦ F (s, x)`. Differentiating the spatial derivative in the parameter
gives the spatial derivative of this velocity, since mixed partial derivatives commute. This is
the identity that relates the derivative of the pullback along a parametric family to a Lie
bracket. Over `ℝ` or `ℂ` the required smoothness is `C²`. Over a general nontrivially normed field
it is analyticity. For a curried family `u : 𝕜 → E → F'` the parameter velocity is the derivative
of `uncurry u` in the direction `(1, 0)`.

## ii. Key results

- `timeFDeriv` : the parameter velocity of a parametric map.
- `hasDerivAt_parameterCurve` : the parameter velocity is the derivative of the parameter curve.
- `ContDiffAt.deriv_parameterCurve_eventuallyEq_timeFDeriv` : near a point the derivatives of the
  parameter curves form the parameter-velocity field.
- `contDiffAt_deriv_slice_left` : a partial derivative of a `C^(n+1)` map is `C^n`.
- `deriv_deriv_slice_left` : symmetry of the mixed partial derivatives.
- `hasDerivAt_parameterCurve_uncurry` : the parameter velocity of a curried family is the
  derivative of `uncurry u` in the direction `(1, 0)`.

## iii. Table of contents

- A. Mixed derivatives of a parametric map
- B. Derivatives along slices

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Calculus.ParametricFDeriv`.

-/

/-! ## A. Mixed derivatives of a parametric map -/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {𝕜 E F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The parameter velocity of a parametric map at `(t, x)`. If `F` is not differentiable there,
this is the junk value `0`. -/
def timeFDeriv (F : 𝕜 × E → F') (t : 𝕜) (x : E) : F' :=
  fderiv 𝕜 F (t, x) (1, 0)

@[simp]
theorem timeFDeriv_apply (F : 𝕜 × E → F') (t : 𝕜) (x : E) :
    timeFDeriv F t x = fderiv 𝕜 F (t, x) (1, 0) :=
  (rfl)

/-- The parameter velocity, as a function of the spatial variable. -/
theorem timeFDeriv_eq (F : 𝕜 × E → F') (t : 𝕜) :
    timeFDeriv F t = fun x => fderiv 𝕜 F (t, x) (1, 0) :=
  (rfl)

/-- The parameter velocity is the derivative of the parameter curve `fun s ↦ F (s, x)`. -/
theorem hasDerivAt_parameterCurve {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : DifferentiableAt 𝕜 F (t, x)) :
    HasDerivAt (fun s => F (s, x)) (timeFDeriv F t x) t := by
  simpa only [timeFDeriv_apply, Function.comp_def, ContinuousLinearMap.inl_apply] using
    hF.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left t x).hasDerivAt

namespace ContDiffAt

/-- Near `x`, the derivative of each parameter curve is the parameter-velocity field. -/
theorem deriv_parameterCurve_eventuallyEq_timeFDeriv {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : ContDiffAt 𝕜 1 F (t, x)) :
    (fun y ↦ deriv (fun s ↦ F (s, y)) t) =ᶠ[nhds x] timeFDeriv F t := by
  obtain ⟨w, hw, hFw⟩ := hF.contDiffOn (m := 1) le_rfl (by simp)
  have hdiff : ∀ᶠ z in nhds ((t, x) : 𝕜 × E), DifferentiableAt 𝕜 F z :=
    (hFw.differentiableOn one_ne_zero).eventually_differentiableAt hw
  have hsnd : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 F (t, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hdiff
  filter_upwards [hsnd] with y hy
  exact (hasDerivAt_parameterCurve hy).deriv

end ContDiffAt

/-- If `u` is `C^(n+1)` at `(a, b)`, then its partial derivative in the first variable along the
vertical line through `a` is `C^n` at `b`. -/
theorem contDiffAt_deriv_slice_left {n : ℕ∞ω} {u : 𝕜 × E → F'} {a : 𝕜} {b : E}
    (hu : ContDiffAt 𝕜 (n + 1) u (a, b)) :
    ContDiffAt 𝕜 n (fun y ↦ deriv (fun s ↦ u (s, y)) a) b := by
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (hu.of_le le_add_self).deriv_parameterCurve_eventuallyEq_timeFDeriv
  rw [timeFDeriv_eq]
  exact ((hu.fderiv_right le_rfl).comp b (contDiff_prodMk_right a).contDiffAt).clm_apply
    contDiffAt_const

/-- Symmetry of the mixed partial derivatives. Near a point where `u` is `C²` (`C^ω` over a
field other than `ℝ` or `ℂ`), the derivative in the second variable of the partial derivative of
`u` in the first variable is the second derivative of `u` in the directions `(1, 0)` and
`(0, 1)`. -/
theorem deriv_deriv_slice_left {n : ℕ∞ω} {u : 𝕜 × 𝕜 → F'} {a t : 𝕜}
    (hu : ContDiffAt 𝕜 n u (a, t)) (hn : minSmoothness 𝕜 2 ≤ n) :
    deriv (fun r ↦ deriv (fun s ↦ u (s, r)) a) t =
      fderiv 𝕜 (fderiv 𝕜 u) (a, t) (1, 0) (0, 1) := by
  have h2 : ContDiffAt 𝕜 2 u (a, t) := hu.of_le (le_minSmoothness.trans hn)
  have hD : DifferentiableAt 𝕜 (fderiv 𝕜 u) (a, t) :=
    (h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h := hasDerivAt_fderiv_apply_snd hD ((1 : 𝕜), (0 : 𝕜))
  rw [(h.congr_of_eventuallyEq
      (h2.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv).deriv,
    hu.isSymmSndFDerivAt hn]

/-!

## B. Derivatives along slices

-/

noncomputable section

open scoped ContDiff Topology

section

section

open Filter ContinuousLinearMap

open scoped ContDiff Topology

variable {𝕜 E F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- For a function `u` of a scalar parameter and a spatial variable, the derivative of the
parameter curve `s ↦ u s x` is the derivative of `uncurry u` in the direction `(1, 0)`. This is
`hasDerivAt_parameterCurve` for `uncurry u`, with the parameter velocity unfolded. -/
theorem hasDerivAt_parameterCurve_uncurry {u : 𝕜 → E → F'} {t : 𝕜} {x : E}
    (hu : DifferentiableAt 𝕜 (Function.uncurry u) (t, x)) :
    HasDerivAt (fun s ↦ u s x) (fderiv 𝕜 (Function.uncurry u) (t, x) (1, 0)) t := by
  simpa only [Function.uncurry_apply_pair, timeFDeriv_apply] using hasDerivAt_parameterCurve hu

end

end

end
