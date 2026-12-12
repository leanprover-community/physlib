/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!

# Differentiating a curve into the total space of a fibre bundle

A curve into a total space is differentiable exactly when its base curve and fibre coordinate are.

## i. Overview

A curve `z` into the total space of a fibre bundle is read near a parameter `t` in the chart of the
total space centred at `z t`. By `FiberBundle.extChartAt` that chart is the trivialization at the
base point followed by the base chart there. The reading of `z` is thus the pair of its base curve
in the base chart and its fibre coordinate in the trivialization. Hence the curve has a manifold
derivative within a parameter set exactly when it is continuous there and those two readings have
derivatives. In a vector bundle the line `r ↦ a + r • b` in a fibre has velocity `(0, ξ)`.

## ii. Key results

- `Manifold.hasMFDerivWithinAt_totalSpace_curve_iff` : the manifold derivative of a curve into a
  total space in terms of its base curve and fibre coordinate.
- `Manifold.hasMFDerivAt_totalSpace_curve_iff` : the unrestricted case.
- `Manifold.hasMFDerivWithinAt_totalSpace_curve_iff_of_continuousWithinAt` : the criterion for a
  curve known to be continuous.
- `Manifold.hasMFDerivAt_totalSpaceMk_add_smul` : the velocity of a line in a fibre.

## iii. Table of contents

- A. Differentiating a curve into the total space of a fibre bundle

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace`.

-/

/-! ## A. Differentiating a curve into the total space of a fibre bundle -/

public section

open Bundle Filter Set
open scoped Manifold Topology

noncomputable section

variable
  {𝕜 B F : Type*} {V : B → Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F V]
  {z : 𝕜 → TotalSpace F V} {s : Set 𝕜} {t : 𝕜} {a : EB} {b : F}

namespace Manifold

/-- A curve into the total space which is continuous within `s` at `t` has a manifold derivative
there exactly when its base curve, read in the base chart at the current base point, and its fibre
coordinate, read in the trivialization at that same point, have the corresponding derivatives.
This is `Manifold.hasMFDerivWithinAt_totalSpace_curve_iff` with the continuity of the curve
supplied as a hypothesis rather than as a conjunct. -/
theorem hasMFDerivWithinAt_totalSpace_curve_iff_of_continuousWithinAt
    (hz : ContinuousWithinAt z s t) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) ↔
      HasDerivWithinAt (fun r ↦ extChartAt IB (z t).proj (z r).proj) a s t ∧
        HasDerivWithinAt (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) b s t := by
  set x₀ := (z t).proj
  set e := trivializationAt F V x₀
  have hmem : ∀ᶠ r in 𝓝[s] t, (z r).proj ∈ e.baseSet :=
    hz.preimage_mem_nhdsWithin
      ((e.open_baseSet.preimage (FiberBundle.continuous_proj F V)).mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V x₀))
  have hfun : writtenInExtChartAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) t z =ᶠ[𝓝[s] t]
      fun r ↦ (extChartAt IB x₀ (z r).proj, (e (z r)).2) := by
    filter_upwards [hmem] with r hr
    rw [writtenInExtChartAt, FiberBundle.extChartAt, extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_apply, id_eq,
      PartialEquiv.trans_apply, PartialEquiv.prod_coe, OpenPartialHomeomorph.coe_toPartialEquiv,
      Trivialization.coe_coe]
    rw [Trivialization.coe_fst _ (e.mem_source.2 hr)]
  have hx : writtenInExtChartAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) t z t =
      (extChartAt IB x₀ (z t).proj, (e (z t)).2) := by
    rw [writtenInExtChartAt, FiberBundle.extChartAt, extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_apply, id_eq,
      PartialEquiv.trans_apply, PartialEquiv.prod_coe, OpenPartialHomeomorph.coe_toPartialEquiv,
      Trivialization.coe_coe]
    rw [Trivialization.coe_fst _
      (e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt F V x₀))]
  have key : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) z s t
        ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) ↔
      HasDerivWithinAt (fun r ↦ (extChartAt IB x₀ (z r).proj, (e (z r)).2)) (a, b) s t := by
    -- There is no general characterization theorem for `HasMFDerivWithinAt` with a manifold
    -- target, so expose its defining continuity-and-chart-derivative pair before simplifying the
    -- model spaces and replacing the written chart map by `hfun`.
    change (ContinuousWithinAt z s t ∧ _) ↔ _
    rw [extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id_eq, id_eq,
      ModelWithCorners.range_eq_univ, inter_univ, and_iff_right hz]
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hfun.hasFDerivWithinAt_iff hx]
    rfl
  rw [key]
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.prodMk h.2⟩
  have h' := hasDerivWithinAt_iff_hasFDerivWithinAt.1 h
  exact ⟨hasDerivWithinAt_iff_hasFDerivWithinAt.2
      (h'.fst.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)),
    hasDerivWithinAt_iff_hasFDerivWithinAt.2
      (h'.snd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl))⟩

/-- The manifold derivative of a curve into a total space.  A curve into the total space of a
fibre bundle has the manifold derivative determined by `(a, b)` within the parameter set `s` at
`t` exactly when it is continuous there, its base curve read in the base chart at the current base
point has derivative `a`, and its fibre coordinate read in the trivialization at that point has
derivative `b`. -/
theorem hasMFDerivWithinAt_totalSpace_curve_iff :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) ↔
      ContinuousWithinAt z s t ∧
        HasDerivWithinAt (fun r ↦ extChartAt IB (z t).proj (z r).proj) a s t ∧
          HasDerivWithinAt (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) b s t := by
  refine ⟨fun h ↦ ⟨h.1, (hasMFDerivWithinAt_totalSpace_curve_iff_of_continuousWithinAt h.1).1 h⟩,
    fun h ↦ (hasMFDerivWithinAt_totalSpace_curve_iff_of_continuousWithinAt h.1).2 h.2⟩

/-- The unrestricted case of `Manifold.hasMFDerivWithinAt_totalSpace_curve_iff`. -/
theorem hasMFDerivAt_totalSpace_curve_iff :
    HasMFDerivAt 𝓘(𝕜, 𝕜) (IB.prod 𝓘(𝕜, F)) z t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (a, b)) ↔
      ContinuousAt z t ∧
        HasDerivAt (fun r ↦ extChartAt IB (z t).proj (z r).proj) a t ∧
          HasDerivAt (fun r ↦ (trivializationAt F V (z t).proj (z r)).2) b t := by
  refine hasMFDerivWithinAt_univ.symm.trans ?_
  rw [hasMFDerivWithinAt_totalSpace_curve_iff, continuousWithinAt_univ, hasDerivWithinAt_univ,
    hasDerivWithinAt_univ]

end Manifold

namespace Manifold

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The velocity of a line in a fibre. In the fibre of a vector bundle over `x`, the line
`r ↦ a + r • b` has velocity `(0, ξ)` at `r = 0`, read in the chart at `a`, where `ξ` is the fibre
coordinate of `b` in the trivialization at `x`. -/
theorem hasMFDerivAt_totalSpaceMk_add_smul (x : B) (a b : V x) :
    HasMFDerivAt 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun r : 𝕜 ↦ TotalSpace.mk' F x (a + r • b)) 0
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        ((0 : EB), (trivializationAt F V x).continuousLinearMapAt 𝕜 x b)) := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  -- In the trivialization at `x` the line is the affine line `r ↦ e a + r • e b`.
  have hcoord : (fun r : 𝕜 ↦ (e (TotalSpace.mk' F x (a + r • b))).2) =
      fun r ↦ e.continuousLinearMapAt 𝕜 x a + r • e.continuousLinearMapAt 𝕜 x b := by
    funext r
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e hx, map_add, map_smul]
  -- The line stays in the fibre over `x`, by definition of its points.
  have hproj : (TotalSpace.mk' F x (a + (0 : 𝕜) • b)).proj = x := rfl
  rw [hasMFDerivAt_totalSpace_curve_iff]
  refine ⟨(FiberBundle.continuousAt_totalSpace F _).2 ⟨continuousAt_const, ?_⟩,
    hasDerivAt_const (0 : 𝕜) (extChartAt IB x x), ?_⟩
  · rw [hproj, hcoord]
    fun_prop
  · rw [hproj, hcoord]
    have h := ((hasDerivAt_id' (0 : 𝕜)).smul_const (e.continuousLinearMapAt 𝕜 x b)).const_add
      (e.continuousLinearMapAt 𝕜 x a)
    rwa [one_smul] at h

end Manifold

end
