/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent

/-!

# The cotangent bundle of a manifold

The cotangent bundle `T*M` as a manifold and its preferred charts.

## i. Overview

The cotangent bundle `T*M` of a manifold `M` modelled on `I : ModelWithCorners 𝕜 E H` is the
total space of the bundle of continuous linear functionals on the tangent spaces. It is the phase
space of a mechanical system with configuration space `M`. Its preferred chart at a covector sends
a covector to the coordinates of its base point and to the covector read in the tangent chart.
In these charts a map into a single fibre has derivative with vanishing base component.

## ii. Key results

- `CotangentBundle` : the cotangent bundle of a manifold.
- `CotangentBundle.continuousLinearMapAt_trivializationAt_self` : over its own base point a
  covector is its own coordinate covector.
- `CotangentBundle.extChartAt_apply` : the preferred chart of the cotangent bundle.
- `CotangentBundle.extChartAt_symm_apply` : the inverse of the preferred chart.
- `CotangentBundle.hasMFDerivAt_mk` : the derivative of a map into one fibre.

## iii. Table of contents

- A. The cotangent bundle of a manifold

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic`.

-/

/-! ## A. The cotangent bundle of a manifold -/

public section

open Bundle Set
open scoped Manifold

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H]

/-- The cotangent bundle of a manifold `M` modelled on `I`: the total space of the bundle whose
fibre at `x` is the space of continuous linear functionals on `TangentSpace I x`. It is a manifold
modelled on `I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)`. -/
abbrev CotangentBundle (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :=
  TotalSpace (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜)

namespace CotangentBundle

variable {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 1 M]

/-- Read in the canonical trivialization at `x`, a covector at `x` itself is its own coordinate
covector, as tangent vectors at `x` are in the tangent trivialization at `x`. -/
@[simp]
theorem continuousLinearMapAt_trivializationAt_self (x : M) (p : TangentSpace I x →L[𝕜] 𝕜) :
    (trivializationAt (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) x).continuousLinearMapAt
      𝕜 x p = p := by
  refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _
    (FiberBundle.mem_baseSet_trivializationAt (E →L[𝕜] 𝕜)
      (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) x) p).trans ?_
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply]
  exact congrArg p (Manifold.symmL_trivializationAt_self x v)

/-- The preferred chart of the cotangent bundle at `z₀` sends a covector `z` to the chart image of
its base point and to the covector precomposed with the inverse of the tangent chart at `z₀`. -/
theorem extChartAt_apply (z₀ z : CotangentBundle I M) :
    extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀ z =
      (extChartAt I z₀.proj z.proj,
        z.2 ∘L (trivializationAt E (TangentSpace I) z₀.proj).symmL 𝕜 z.proj) := by
  simp [ContinuousLinearMap.inCoordinates]

/-- The inverse of the preferred chart of the cotangent bundle at `z₀` sends a point `q` of the
base chart and a model covector `p` to the covector `p` composed with the tangent chart, at the
point of `M` with coordinates `q`. -/
theorem extChartAt_symm_apply (z₀ : CotangentBundle I M) {q : E} (p : E →L[𝕜] 𝕜)
    (hq : q ∈ (extChartAt I z₀.proj).target) :
    (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).symm (q, p) =
      TotalSpace.mk' (E →L[𝕜] 𝕜) ((extChartAt I z₀.proj).symm q)
        (p ∘L (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt 𝕜
          ((extChartAt I z₀.proj).symm q)) := by
  have hx := (extChartAt I z₀.proj).map_target hq
  have hb : (extChartAt I z₀.proj).symm q ∈
      (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa [extChartAt_source] using hx
  have hw : TotalSpace.mk' (E →L[𝕜] 𝕜) ((extChartAt I z₀.proj).symm q)
      (p ∘L (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt 𝕜
        ((extChartAt I z₀.proj).symm q)) ∈ (extChartAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) z₀).source := by
    simp only [extChartAt_source] at hx
    simpa [FiberBundle.chartedSpace_chartAt, hom_trivializationAt_apply] using hx
  rw [← (extChartAt _ z₀).left_inv hw, extChartAt_apply]
  congr
  · exact ((extChartAt I z₀.proj).right_inv hq).symm
  · ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt_symmL hb]

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X] in
/-- The derivative of a map into one fibre. If `c : X → E →L[𝕜] 𝕜` has derivative `c'` at `y`,
then `y ↦ (q, c y)`, a map into the fibre of the cotangent bundle over the fixed point `q`, has
derivative `w ↦ (0, c' w)` at `y`, read in the preferred chart at `(q, c y)`: the base coordinate
does not move, and over `q` the tangent trivialization at `q` is the identity. -/
theorem hasMFDerivAt_mk (q : M) {c : X → E →L[𝕜] 𝕜} {y : X}
    {c' : TangentSpace IX y →L[𝕜] E →L[𝕜] 𝕜} (hc : HasMFDerivAt IX 𝓘(𝕜, E →L[𝕜] 𝕜) c y c') :
    HasMFDerivAt IX (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] 𝕜) (E := fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) q (c y)) y
      ((ContinuousLinearMap.inr 𝕜 E (E →L[𝕜] 𝕜)).comp c') := by
  set e := trivializationAt (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
  refine ⟨(FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_const, ?_⟩, ?_⟩
  · -- In the trivialization at `q`, the fibre coordinate is a continuous linear image of `c`.
    have hcoord : (fun y' ↦ (e (TotalSpace.mk' (E →L[𝕜] 𝕜) q (c y'))).2) =
        fun y' ↦ e.continuousLinearMapAt 𝕜 q (c y') :=
      funext fun y' ↦ (e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hq _).symm
    exact hcoord ▸ (e.continuousLinearMapAt 𝕜 q).continuous.continuousAt.comp hc.1
  · -- In charts the map is `u ↦ (φ q, c u)`, where `φ` is the extended chart at `q`.
    have hw : writtenInExtChartAt IX (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) y
        (fun y ↦ TotalSpace.mk' (E →L[𝕜] 𝕜) (E := fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) q (c y)) =
        fun u ↦ (extChartAt I q q, writtenInExtChartAt IX 𝓘(𝕜, E →L[𝕜] 𝕜) y c u) := by
      funext u
      refine Prod.ext rfl (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_apply,
        extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact congrArg _ (Manifold.symmL_trivializationAt_self q w)
    rw [hw]
    exact ((hasFDerivWithinAt_const _ _ _).prodMk hc.2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)

end CotangentBundle
