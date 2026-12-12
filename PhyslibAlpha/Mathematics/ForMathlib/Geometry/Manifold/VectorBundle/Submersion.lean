/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Submersion

/-!

# The bundle projection in preferred charts

The preferred charts of the total space of a fibre bundle and the derivative of its projection.

## i. Overview

For a fibre bundle `V` with model fibre `F` over a manifold `B`, the preferred chart of the total
space at `p` is the trivialization at `p.proj` followed by the chart of the base. In such a chart
and the chart of the base at `p.proj`, the bundle projection is the first projection `(u, v) ↦ u`.
Hence the derivative of the projection keeps the base coordinate of a tangent vector. This makes
the projection a submersion with the model fibre as a complement.

## ii. Key results

- `Bundle.mem_extChartAt_source_iff` : the source of a preferred chart of the total space.
- `Bundle.extChartAt_apply_of_mem_baseSet` : the coordinates of a point in a preferred chart.
- `Bundle.extChartAt_symm_apply_of_mem_baseSet` : the inverse of a preferred chart.
- `Bundle.proj_extChartAt_symm` : the projection read through a preferred chart.
- `Bundle.mfderiv_proj_comp_mfderivWithin_extChartAt_symm` : the derivative of the projection in a
  preferred chart.
- `Bundle.mfderiv_proj` : the derivative of the bundle projection is the first projection.

## iii. Table of contents

- A. The bundle projection in preferred charts

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorBundle.Submersion`.

-/

/-! ## A. The bundle projection in preferred charts -/

public section

open Bundle Filter Set
open scoped Manifold Topology

namespace Bundle

variable {𝕜 B F EB HB : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F V]
  [IsManifold IB n B] [IsManifold (IB.prod 𝓘(𝕜, F)) n (TotalSpace F V)]

/-- A point of the target of a preferred chart of the total space has its first coordinate in the
target of the corresponding chart of the base. -/
theorem fst_mem_extChartAt_target (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) : y.1 ∈ (extChartAt IB p.proj).target := by
  rw [FiberBundle.extChartAt_target] at hy
  exact hy.1.1

/-- Read through the inverse of a preferred chart of the total space, the bundle projection is the
inverse of the base chart applied to the first coordinate. -/
theorem proj_extChartAt_symm (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) :
    ((extChartAt (IB.prod 𝓘(𝕜, F)) p).symm y).proj = (extChartAt IB p.proj).symm y.1 := by
  rw [FiberBundle.extChartAt_target] at hy
  simp only [FiberBundle.extChartAt, PartialEquiv.trans_symm_eq_symm_trans_symm,
    PartialEquiv.coe_trans, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
    PartialEquiv.prod_coe, PartialEquiv.refl_coe, Function.comp_apply, id]
  rw [OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    (trivializationAt F V p.proj).proj_symm_apply' hy.1.2]

/-- A point of the total space lies in the source of the preferred chart at `p` exactly when its
base point lies in the base set of the trivialization at `p.proj` and in the source of the chart of
the base at `p.proj`. -/
theorem mem_extChartAt_source_iff (p x : TotalSpace F V) :
    x ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).source ↔
      x.proj ∈ (trivializationAt F V p.proj).baseSet ∧ x.proj ∈ (extChartAt IB p.proj).source := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_source, mem_inter_iff, mem_preimage, PartialEquiv.prod_source,
    PartialEquiv.refl_source, mem_prod, mem_univ, and_true, Trivialization.mem_source]
  refine and_congr_right fun h ↦ ?_
  simp [Trivialization.coe_fst' _ h]

/-- In the preferred chart at `p`, a point over the base set of the trivialization at `p.proj` has
coordinates its base point in the chart of the base and its fibre coordinate in that
trivialization. -/
theorem extChartAt_apply_of_mem_baseSet (p : TotalSpace F V) {x : TotalSpace F V}
    (hx : x.proj ∈ (trivializationAt F V p.proj).baseSet) :
    extChartAt (IB.prod 𝓘(𝕜, F)) p x =
      (extChartAt IB p.proj x.proj, (trivializationAt F V p.proj x).2) := by
  rw [FiberBundle.extChartAt]
  simp [Trivialization.coe_fst' _ hx]

/-- The inverse of the preferred chart at `p` sends `(y, w)`, with `y` over the base set of the
trivialization at `p.proj`, to the vector over `(extChartAt IB p.proj).symm y` with fibre
coordinate `w` in that trivialization. -/
theorem extChartAt_symm_apply_of_mem_baseSet [∀ x, Zero (V x)] (p : TotalSpace F V) {y : EB}
    (hy : (extChartAt IB p.proj).symm y ∈ (trivializationAt F V p.proj).baseSet) (w : F) :
    (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm (y, w) =
      ⟨(extChartAt IB p.proj).symm y,
        (trivializationAt F V p.proj).symm ((extChartAt IB p.proj).symm y) w⟩ := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.coe_trans,
    PartialEquiv.prod_symm, PartialEquiv.refl_symm, Function.comp_apply, PartialEquiv.prod_coe,
    PartialEquiv.refl_coe, id_eq]
  rw [OpenPartialHomeomorph.coe_toPartialEquiv_symm, Trivialization.mk_symm _ hy w]

/-- The derivative of the bundle projection in a preferred chart. Composed with the derivative
of the inverse of a preferred chart of the total space, the derivative of the projection is the
derivative of the inverse base chart applied to the first coordinate. -/
theorem mfderiv_proj_comp_mfderivWithin_extChartAt_symm [IsManifold IB 1 B]
    [IsManifold (IB.prod 𝓘(𝕜, F)) 1 (TotalSpace F V)] (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) ((extChartAt (IB.prod 𝓘(𝕜, F)) p).symm y) ∘L
        mfderivWithin 𝓘(𝕜, EB × F) (IB.prod 𝓘(𝕜, F)) (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm
          (range (IB.prod 𝓘(𝕜, F))) y =
      mfderivWithin 𝓘(𝕜, EB) IB (extChartAt IB p.proj).symm (range IB) y.1 ∘L
        ContinuousLinearMap.fst 𝕜 EB F := by
  have huniq : UniqueDiffWithinAt 𝕜 (range (IB.prod 𝓘(𝕜, F))) y :=
    (IB.prod 𝓘(𝕜, F)).uniqueDiffOn y (extChartAt_target_subset_range p hy)
  have hproj : π F V ∘ (extChartAt (IB.prod 𝓘(𝕜, F)) p).symm
      =ᶠ[𝓝[range (IB.prod 𝓘(𝕜, F))] y] (extChartAt IB p.proj).symm ∘ Prod.fst := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with y' hy'
    exact proj_extChartAt_symm p hy'
  rw [← mfderiv_comp_mfderivWithin y
      ((contMDiff_proj V _).mdifferentiableAt one_ne_zero)
      (mdifferentiableWithinAt_extChartAt_symm hy) huniq.uniqueMDiffWithinAt,
    hproj.mfderivWithin_eq (proj_extChartAt_symm p hy),
    mfderivWithin_comp y (u := range IB)
      (mdifferentiableWithinAt_extChartAt_symm (fst_mem_extChartAt_target p hy))
      differentiableWithinAt_fst.mdifferentiableWithinAt ?_ huniq.uniqueMDiffWithinAt,
    mfderivWithin_eq_fderivWithin, fderivWithin_fst huniq]
  · -- The tangent spaces of the model spaces are the model spaces themselves.
    rfl
  · intro y' hy'
    rw [ModelWithCorners.range_prod] at hy'
    exact hy'.1

/-- The derivative of the bundle projection is the first projection. Tangent vectors at a
point `p` of the total space are read in the preferred chart at `p`, as pairs of a base and a fibre
coordinate, and tangent vectors of the base in the chart at `p.proj`; in these coordinates the
derivative of the projection keeps the base coordinate. -/
theorem mfderiv_proj (p : TotalSpace F V) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) p = ContinuousLinearMap.fst 𝕜 EB F := by
  refine HasMFDerivAt.mfderiv ⟨(FiberBundle.continuous_proj F V).continuousAt, ?_⟩
  have hy := mem_extChartAt_target (I := IB.prod 𝓘(𝕜, F)) p
  -- In the preferred charts the projection is the first projection of the model.
  refine (hasFDerivAt_fst (𝕜 := 𝕜) (E := EB) (F := F)).hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, proj_extChartAt_symm p hy,
      (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]
  · simp only [writtenInExtChartAt, Function.comp_apply, proj_extChartAt_symm p hy,
      (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]

end Bundle
