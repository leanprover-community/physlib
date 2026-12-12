/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Submersion
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts

/-!

# Charts and trivializations of the tangent bundle

The canonical tangent-bundle trivialization over its own base point and the transition maps of
the tangent bundle.

## i. Overview

The canonical trivialization of the tangent bundle at a point `x` is built from the chart at `x`,
so on the fibre over `x` itself it is the identity. In the tangent-bundle chart at `v` the fibre
coordinate of `v` is therefore `v` itself. For a boundaryless model the change of tangent-bundle
charts sends coordinates `(q, u)` to `(φ q, Dφ_q u)`, where `φ` is the change of base charts. This
is the transformation law of positions and velocities under a change of coordinates.

## ii. Key results

- `TangentBundle.coe_chartAt_snd` : the fibre component of a tangent-bundle chart is a tangent
  coordinate change.
- `Manifold.symmL_trivializationAt_self` : over its own base point the inverse of the canonical
  trivialization is the identity.
- `Manifold.extChartAt_tangent_self_snd` : in the tangent-bundle chart at `v` the fibre
  coordinate of `v` is `v`.
- `Manifold.extChartAt_tangent_eq_fderiv` : the transition maps of the tangent bundle are
  `(q, u) ↦ (φ q, Dφ_q u)`.
- `Manifold.extChartAt_tangent_symm_eventuallyEq` : the same change of charts near a point.
- `Manifold.instT2SpaceTangentBundleModelSpace` : the tangent bundle of a model space is
  Hausdorff.

## iii. Table of contents

- A. Charts and trivializations of the tangent bundle

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic`.

-/

/-! ## A. Charts and trivializations of the tangent bundle -/

public section

open Bundle Filter Manifold Module Set TopologicalSpace
open scoped Bundle Manifold Topology ContDiff

noncomputable section

namespace TangentBundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse of the extended chart at `x` sends its target into the base set of the canonical
tangent-bundle trivialization at `x`. -/
theorem extChartAt_symm_mem_trivializationAt_baseSet [IsManifold I 1 M] {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (extChartAt I x).symm z ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  exact (extChartAt I x).map_target hz

/-- The second component of the chart of a tangent bundle at `q`, read at any point `p`: it is the
tangent coordinate change from the chart at the base point of `p` to the chart at the base point
of `q`, applied to the fibre component of `p`.  Together with `TangentBundle.coe_chartAt_fst`
this describes the tangent-bundle charts completely. -/
@[simp, mfld_simps]
theorem coe_chartAt_snd [IsManifold I 1 M] {p q : TangentBundle I M} :
    (chartAt (ModelProd H E) q p).2 =
      tangentCoordChange I p.1 q.1 p.1 p.2 := by
  -- After unfolding the tangent-bundle chart, the fibre-to-model-space conversion is
  -- definitionally the tangent coordinate change; no separate conversion lemma is needed.
  rw [TangentBundle.chartAt]
  rfl

end TangentBundle

namespace Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section BasePoint

variable [IsManifold I 1 M]

/-- Over its own base point the canonical trivialization of the tangent bundle is the
identity. -/
@[simp]
theorem continuousLinearMapAt_trivializationAt_self (x : M) (v : E) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- The inverse form of `Manifold.continuousLinearMapAt_trivializationAt_self`: over its
own base point, the inverse of the canonical trivialization is the identity. -/
@[simp]
theorem symmL_trivializationAt_self (x : M) (v : E) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 x v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- In the tangent-bundle chart at `v`, the fibre coordinate of `v` itself is `v`: the chart reads
fibres through the tangent coordinate change from the chart at `v.proj` to itself, which is the
identity at `v.proj`. -/
theorem extChartAt_tangent_self_snd (v : TangentBundle I M) :
    (extChartAt I.tangent v v).2 = v.2 := by
  simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_snd,
    modelWithCornersSelf_coe, id_eq, TangentBundle.coe_chartAt_snd]
  exact tangentCoordChange_self (mem_extChartAt_source v.proj)

/-- A point with coordinates `y` in the tangent-bundle chart at `v` lies over the base set of the
trivialization at `v.proj`, and its fibre coordinate there is `y.2`. -/
theorem extChartAt_tangent_symm_mem_baseSet_and_snd (v : TangentBundle I M) {y : E × E}
    (hy : y ∈ (extChartAt I.tangent v).target) :
    ((extChartAt I.tangent v).symm y).proj ∈ (trivializationAt E (TangentSpace I) v.proj).baseSet ∧
      (trivializationAt E (TangentSpace I) v.proj ((extChartAt I.tangent v).symm y)).2 = y.2 := by
  set w := (extChartAt I.tangent v).symm y
  have hb : w.proj ∈ (trivializationAt E (TangentSpace I) v.proj).baseSet :=
    Bundle.proj_extChartAt_symm v hy ▸ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
      (Bundle.fst_mem_extChartAt_target v hy)
  refine ⟨hb, ?_⟩
  rw [← (extChartAt I.tangent v).right_inv hy, Bundle.extChartAt_apply_of_mem_baseSet v hb]

/-- The differential of the extended chart at `x₀`, at a point `x` of its source, is inverted by
the inverse of the canonical tangent-bundle trivialization at `x₀`.  This is the inverse form of
`TangentBundle.symmL_trivializationAt`. -/

theorem inverse_mfderiv_extChartAt (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    (mfderiv% (extChartAt I x₀) x).inverse =
      (trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x := by
  rw [ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx),
    ← TangentBundle.symmL_trivializationAt (by simpa using hx)]

end BasePoint

section TangentChart

/-- A point of `TM` in the common domain of the tangent charts at `z` and `q` is sent by the
change from the chart at `z` to the chart at `q` to the pair consisting of the base coordinate
change and the fibre coordinate change. -/
private theorem extChartAt_tangent_symm_trans_eq [IsManifold I 1 M] (z q : TangentBundle I M)
    {a : E × E}
    (ha : a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source) :
    extChartAt I.tangent q ((extChartAt I.tangent z).symm a) =
      (extChartAt I q.proj ((extChartAt I z.proj).symm a.1),
        tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2) := by
  change a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source at ha
  let b := (extChartAt I.tangent z).symm a
  have ha_target : a ∈ (extChartAt I.tangent z).target := ha.1
  have hbzT : b ∈ (extChartAt I.tangent z).source :=
    (extChartAt I.tangent z).map_target ha_target
  have hbqT : b ∈ (extChartAt I.tangent q).source := ha.2
  have hbz : b.proj ∈ (extChartAt I z.proj).source := by
    rw [extChartAt_source] at hbzT ⊢
    exact (TangentBundle.mem_chart_source_iff b z).1 hbzT
  have hbq : b.proj ∈ (extChartAt I q.proj).source := by
    rw [extChartAt_source] at hbqT ⊢
    exact (TangentBundle.mem_chart_source_iff b q).1 hbqT
  have hright : extChartAt I.tangent z b = a :=
    (extChartAt I.tangent z).right_inv ha_target
  -- A tangent-bundle chart is a product of the base chart and the fibre coordinate change.
  -- Projecting `hright` exposes those two definitional components.
  have hbase : extChartAt I z.proj b.proj = a.1 := by
    have h := congrArg Prod.fst hright
    change extChartAt I z.proj b.proj = a.1 at h
    exact h
  have hfiber : tangentCoordChange I b.proj z.proj b.proj b.2 = a.2 := by
    have h := congrArg Prod.snd hright
    change tangentCoordChange I b.proj z.proj b.proj b.2 = a.2 at h
    exact h
  have hy : (extChartAt I z.proj).symm a.1 = b.proj := by
    rw [← hbase]
    exact (extChartAt I z.proj).left_inv hbz
  have hsecond : (extChartAt I.tangent q b).2 =
      tangentCoordChange I z.proj q.proj b.proj a.2 := by
    rw [← hfiber]
    have hcomp := tangentCoordChange_comp (I := I) (w := b.proj) (x := z.proj)
      (y := q.proj) (z := b.proj) (v := b.2)
      ⟨⟨mem_extChartAt_source b.proj, hbz⟩, hbq⟩
    -- The domain and codomain tangent spaces are modelled by `E`; expose that representation to
    -- apply the coordinate-change composition theorem.
    change tangentCoordChange I b.proj q.proj b.proj b.2 = _
    exact hcomp.symm
  -- Compare the two product coordinates separately.
  apply Prod.ext
  · change extChartAt I q.proj b.proj = extChartAt I q.proj ((extChartAt I z.proj).symm a.1)
    rw [hy]
  · change (extChartAt I.tangent q b).2 =
      tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2
    simpa only [hy] using hsecond

/-- Transition maps of the tangent bundle. For a boundaryless model, a tangent vector `w` in
the sources of the tangent charts at `w₀` and `w₁` has coordinates `(φ q, Dφ_q u)` in the chart at
`w₁`, where `(q, u)` are its coordinates in the chart at `w₀` and `φ` is the change of base charts
from `w₀.proj` to `w₁.proj`. -/
theorem extChartAt_tangent_eq_fderiv [IsManifold I 1 M] [I.Boundaryless]
    {w₀ w₁ w : TangentBundle I M} (h₀ : w ∈ (extChartAt I.tangent w₀).source)
    (h₁ : w ∈ (extChartAt I.tangent w₁).source) :
    extChartAt I.tangent w₁ w =
      ((extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) (extChartAt I.tangent w₀ w).1,
        fderiv 𝕜 (extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm)
          (extChartAt I.tangent w₀ w).1 (extChartAt I.tangent w₀ w).2) := by
  set a := extChartAt I.tangent w₀ w
  have haT : a ∈ (extChartAt I.tangent w₀).target := (extChartAt I.tangent w₀).map_source h₀
  have ha : a ∈ ((extChartAt I.tangent w₀).symm ≫ extChartAt I.tangent w₁).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨haT, ?_⟩
    rw [mem_preimage, (extChartAt I.tangent w₀).left_inv h₀]
    exact h₁
  have h := extChartAt_tangent_symm_trans_eq w₀ w₁ ha
  rw [(extChartAt I.tangent w₀).left_inv h₀] at h
  have ha₁ : a.1 ∈ (extChartAt I w₀.proj).target := by
    rw [FiberBundle.extChartAt_target] at haT
    exact haT.1.1
  rw [h, tangentCoordChange_def, (extChartAt I w₀.proj).right_inv ha₁, I.range_eq_univ,
    fderivWithin_univ]
  -- The fibre coordinate change is the derivative applied to `a.2`, read in `E`.
  rfl

/-- Changes of tangent-bundle charts, near a point. For a boundaryless model, near the
coordinates in the chart at `w₀` of a tangent vector `w` in the sources of the tangent charts at
`w₀` and `w₁`, the inverse of the chart at `w₀` is the inverse of the chart at `w₁` precomposed with
`(q, u) ↦ (φ q, Dφ_q u)`, where `φ` is the change of base charts from `w₀.proj` to `w₁.proj`. -/
theorem extChartAt_tangent_symm_eventuallyEq [IsManifold I 1 M] [I.Boundaryless]
    {w₀ w₁ w : TangentBundle I M} (h₀ : w ∈ (extChartAt I.tangent w₀).source)
    (h₁ : w ∈ (extChartAt I.tangent w₁).source) :
    (extChartAt I.tangent w₀).symm =ᶠ[𝓝 (extChartAt I.tangent w₀ w)] fun y ↦
      (extChartAt I.tangent w₁).symm
        ((extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) y.1,
          fderiv 𝕜 (extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) y.1 y.2) := by
  filter_upwards [extChartAt_target_mem_nhds' ((extChartAt I.tangent w₀).map_source h₀),
    extChartAt_preimage_mem_nhds' h₀ (extChartAt_source_mem_nhds' h₁)] with y hy hy'
  have hw := extChartAt_tangent_eq_fderiv ((extChartAt I.tangent w₀).map_target hy) hy'
  rw [(extChartAt I.tangent w₀).right_inv hy] at hw
  rw [← hw, (extChartAt I.tangent w₁).left_inv hy']

end TangentChart

/-- Over equal base points, `tangentSpaceCast` is heterogeneously the identity. -/
theorem heq_tangentSpaceCast {x y : M} (hxy : x = y) (w : TangentSpace I x) :
    HEq (tangentSpaceCast I x y w) w := by
  subst hxy
  rfl

/-- The tangent bundle of a model space is Hausdorff. -/
theorem instT2SpaceTangentBundleModelSpace :
    T2Space (TangentBundle I H) := by
  let _ : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  let _ : T2Space (ModelProd H E) := Prod.t2Space
  exact (tangentBundleModelSpaceHomeomorph I).symm.t2Space

attribute [instance] Manifold.instT2SpaceTangentBundleModelSpace

end Manifold
