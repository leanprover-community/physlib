/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.DifferentialForm
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Alternating
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart
public import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LocalDiffeomorph

/-!

# ExtDeriv

## i. Overview

A rough form `φ : RoughForm I M F k` with values in a fixed normed space is read in the
preferred extended chart at `x₀` as the flat form `φ.inChartAt x₀ : E → E [⋀^Fin k]→L[ℝ] F`:
its pullback along `(extChartAt I x₀).symm`, with derivatives taken within `range I`. The
exterior derivative `mextDerivWithin φ s x` is Mathlib's flat exterior derivative
`extDerivWithin` of the coordinate expression in the chart at `x` itself, taken within
`(extChartAt I x).symm ⁻¹' s ∩ range I` at the chart point of `x`; tangent vectors at `x` are
read in that same chart. `mextDeriv φ` is the version on the whole manifold. This is the
construction of Mathlib's manifold Lie bracket `VectorField.mlieBracketWithin`, transposed to
forms. Like `mfderiv`, both are total, with junk values where the form is not differentiable;
the real hypotheses are carried by the theorems. Working within `range I` makes the
definition meaningful at boundary and corner points.

The coordinate expression of a rough form in two overlapping preferred charts is related by the
pullback along the coordinate change. Exterior differentiation within a manifold subset obeys
the same transport law, provided the subset has unique derivatives and accumulates from its
interior at the point. Consequently, reading `mextDerivWithin` in any preferred chart gives the
flat exterior derivative of the coordinate expression. These identities allow naturality and
iteration of the exterior derivative to be checked in a fixed chart, including at boundary and
corner points. The unrestricted results are the specializations to the whole manifold.

The coordinate expression of a differential form is the fiber coordinate of its section in the
existing alternating tangent-bundle trivialization. Consequently even `C⁰` section regularity
implies coordinate continuity on the extended chart target, including boundary and corner points.
The zero set of a regular form is closed, as can be checked in local bundle trivializations. A
`C⁰` form evaluated on tangent vectors that converge in the tangent bundle converges to the value
on the limit vectors (`TauCeti.IsSmoothForm.tendsto_apply`), as can likewise be read off in the
trivialization at the limit point.

The coordinate expression of a pullback uses the within-range derivative of the map composed
with the inverse source chart. This is the actual manifold chain rule, including boundary
points, and supplies the coefficient transport used in interval and product comparisons.
In top degree, the coefficient of a pullback in a basis is the coordinate Jacobian determinant
times the coefficient of the form; when the two manifolds are modelled on different spaces, the
Jacobian is read in the source model through a linear equivalence of the model spaces.
Pulling a flat form back along a preferred chart and reading it in the same chart recovers the
flat form on the chart target, which is how flat constructions in a chart are moved to the
manifold; conversely, evaluating a form `φ` on the chart source agrees with evaluating
`φ.inChartAt α` on `mvfderiv I (extChartAt I α)` (`TauCeti.RoughForm.apply_eq_inChartAt_mvfderiv`).
Near time `t`, the pullback along a family of maps which sends `y` into the chart at `y` at time `t`
is the flat pullback along the family read in the chart at `y`
(`TauCeti.RoughForm.eventuallyEq_mpullback_compContinuousLinearMap`).

The fibre coordinate of a fixed-coefficient form in the alternating-map bundle is its pullback
along the inverse extended chart. This transfers smooth-section regularity to the flat
regularity needed for exterior differentiation, including within subsets at boundary points.

For a twice continuously differentiable fixed-coefficient differential form, the second exterior
derivative vanishes. The relative theorem applies to subsets with unique derivatives that are
contained in the closure of their interior. The unrestricted theorem therefore includes manifolds
with boundary and corners and needs neither finite dimensionality nor completeness.

## ii. Key results

TODO

## iii. Table of contents

- A. The exterior derivative of differential forms on manifolds
- B. Change of chart for rough differential forms
- C. Coordinate continuity of regular differential forms
- D. Coordinate expressions of actual manifold pullback
- E. Regularity of differential forms in charts
- F. The exterior derivative squares to zero

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv`, `TauCeti.Geometry.Manifold.DifferentialForm.Chart`, `TauCeti.Geometry.Manifold.DifferentialForm.Continuity`, `TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart`, `TauCeti.Geometry.Manifold.DifferentialForm.Regularity`, `TauCeti.Geometry.Manifold.DifferentialForm.Squared`).

-/

/-! ## A. The exterior derivative of differential forms on manifolds -/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- The coordinate expression of a rough form in the preferred extended chart at `x₀`: its
pullback along `(extChartAt I x₀).symm`, with the derivative taken within `range I`. At a
chart coordinate `z`, tangent vectors at `(extChartAt I x₀).symm z` are thus fed to the form in
the coordinates of the chart at `x₀`. Outside the chart target the value is junk. -/

def inChartAt (φ : RoughForm I M F k) (x₀ : M) : E → E [⋀^Fin k]→L[ℝ] F :=
  bundleMpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) φ

theorem inChartAt_apply (φ : RoughForm I M F k) (x₀ : M) (z : E) (v : Fin k → E) :
    φ.inChartAt x₀ z v =
      φ ((extChartAt I x₀).symm z)
        (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z (v i)) :=
  bundleMpullbackWithin_apply _ _ φ z v

@[simp]

theorem inChartAt_add (φ η : RoughForm I M F k) (x₀ : M) :
    (φ + η).inChartAt x₀ = φ.inChartAt x₀ + η.inChartAt x₀ :=
  bundleMpullbackWithin_add _ _ φ η

/-- The coordinate expression commutes with scalar multiplication of the coefficients, by any
scalars acting continuously on the coefficient space and commuting with the real action. -/

@[simp]

theorem inChartAt_smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (φ : RoughForm I M F k) (x₀ : M) :
    (c • φ).inChartAt x₀ = c • φ.inChartAt x₀ :=
  bundleMpullbackWithin_smul _ _ c φ

@[simp]

theorem inChartAt_neg (φ : RoughForm I M F k) (x₀ : M) :
    (-φ).inChartAt x₀ = -φ.inChartAt x₀ := by
  rw [← neg_one_smul ℝ φ, inChartAt_smul, neg_one_smul]

/-- At the centre of its own chart, the coordinate expression of a form is its value there. -/

theorem inChartAt_extChartAt_self [IsManifold I 1 M] (φ : RoughForm I M F k) (x : M) :
    φ.inChartAt x (extChartAt I x x) = φ x := by
  ext v
  rw [inChartAt_apply, mfderivWithin_range_extChartAt_symm, extChartAt_to_inv]
  rfl

end RoughForm

/-- The exterior derivative of a rough form within a set `s`, at a point `x`: the flat exterior
derivative of the coordinate expression of the form in the chart at `x`, within
`(extChartAt I x).symm ⁻¹' s ∩ range I` at the chart point of `x`. Tangent vectors at `x` are
read in the chart at `x`. Total, with junk values where the form is not differentiable. -/

def mextDerivWithin (φ : RoughForm I M F k) (s : Set M) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F :=
  extDerivWithin (E := E) (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x)

/-- The exterior derivative of a rough form. -/

def mextDeriv (φ : RoughForm I M F k) : RoughForm I M F (k + 1) :=
  fun x ↦ mextDerivWithin φ univ x

variable {φ η : RoughForm I M F k} {s t : Set M} {x : M}

theorem mextDerivWithin_def (φ : RoughForm I M F k) (s : Set M) (x : M) :
    mextDerivWithin φ s x =
      extDerivWithin (E := E) (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
        (extChartAt I x x) := (rfl)

@[simp]

theorem mextDerivWithin_univ (φ : RoughForm I M F k) :
    mextDerivWithin φ univ = mextDeriv φ := (rfl)

theorem mextDeriv_def (φ : RoughForm I M F k) (x : M) :
    mextDeriv φ x = extDerivWithin (E := E) (φ.inChartAt x) (range I) (extChartAt I x x) := by
  rw [← mextDerivWithin_univ, mextDerivWithin_def, preimage_univ, univ_inter]

/-- The exterior derivative is additive on forms whose coordinate expressions in the chart at the
point are differentiable there. -/

theorem mextDerivWithin_add (hs : UniqueMDiffWithinAt I s x)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x)) :
    mextDerivWithin (φ + η) s x = mextDerivWithin φ s x + mextDerivWithin η s x := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_add]
  exact extDerivWithin_add hs hφ hη

/-- The exterior derivative is additive on forms whose coordinate expressions in the chart at the
point are differentiable within `range I` there. -/

theorem mextDeriv_add
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) (range I) (extChartAt I x x)) :
    mextDeriv (φ + η) x = mextDeriv φ x + mextDeriv η x := by
  simp only [← mextDerivWithin_univ]
  exact mextDerivWithin_add (uniqueMDiffWithinAt_univ I) (by simpa using hφ) (by simpa using hη)

/-- The exterior derivative commutes with scalar multiplication of the coefficients wherever
derivatives within the set are unique; no differentiability of the form is needed. The scalars
are those of a division semiring acting continuously on the coefficient space and commuting with
the real action, such as `ℝ` itself or `ℂ` on complex coefficients. -/

@[simp]

theorem mextDerivWithin_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (hs : UniqueMDiffWithinAt I s x) :
    mextDerivWithin (c • φ) s x = c • mextDerivWithin φ s x := by
  rw [mextDerivWithin_def, RoughForm.inChartAt_smul]
  exact extDerivWithin_smul_field c _ hs

/-- The exterior derivative commutes with scalar multiplication of the coefficients by a
division semiring acting continuously and commuting with the real action. -/

@[simp]

theorem mextDeriv_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (φ : RoughForm I M F k) :
    mextDeriv (c • φ) = c • mextDeriv φ :=
  funext fun _ ↦ mextDerivWithin_smul c (uniqueMDiffWithinAt_univ I)

@[simp]

theorem mextDeriv_neg (φ : RoughForm I M F k) : mextDeriv (-φ) = -mextDeriv φ := by
  rw [← neg_one_smul ℝ φ, mextDeriv_smul, neg_one_smul]

end
end

/-! ## B. Change of chart for rough differential forms -/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- On an overlap of two preferred charts, a rough form read in the first chart is the pullback of
its expression in the second chart by the coordinate change. -/

theorem inChartAt_eq_compContinuousLinearMap [IsManifold I 1 M]
    (φ : RoughForm I M F k) {x₀ x : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hx : (extChartAt I x₀).symm z ∈ (extChartAt I x).source) :
    φ.inChartAt x₀ z =
      (φ.inChartAt x (extChartAt I x ((extChartAt I x₀).symm z))).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z) := by
  have hleft : (extChartAt I x).symm (extChartAt I x ((extChartAt I x₀).symm z)) =
      (extChartAt I x₀).symm z := (extChartAt I x).left_inv hx
  have hpre : (extChartAt I x₀).symm ⁻¹' (extChartAt I x).source ∈ 𝓝[range I] z :=
    (continuousAt_extChartAt_symm'' hz).continuousWithinAt.preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds' hx)
  have hcoord : ((extChartAt I x).symm ∘ (extChartAt I x ∘ (extChartAt I x₀).symm))
      =ᶠ[𝓝[range I] z] (extChartAt I x₀).symm := by
    filter_upwards [hpre] with a ha
    exact (extChartAt I x).left_inv ha
  have hcomp :
      mfderivWithin 𝓘(ℝ, E) I ((extChartAt I x).symm ∘
        (extChartAt I x ∘ (extChartAt I x₀).symm)) (range I) z =
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
          (extChartAt I x ((extChartAt I x₀).symm z))).comp
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
            (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z) := by
    apply mfderivWithin_comp_of_preimage_mem_nhdsWithin_of_eq
      (I' := 𝓘(ℝ, E)) (I'' := I) (u := range I) z
    · exact mdifferentiableWithinAt_extChartAt_symm ((extChartAt I x).map_source hx)
    · exact ((contDiffWithinAt_ext_coord_change (𝕜 := ℝ) (n := 1) x x₀ (by
        rw [PartialEquiv.trans_source]
        exact ⟨by simpa only [PartialEquiv.symm_source] using hz, hx⟩)).differentiableWithinAt
          (by simp)).mdifferentiableWithinAt
    · filter_upwards [hpre] with a ha
      exact extChartAt_target_subset_range x ((extChartAt I x).map_source ha)
    · exact I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range x₀ hz)
        |>.uniqueMDiffWithinAt
    -- The composition sends `z` to the chart point by definition.
    · rfl
  rw [hcoord.mfderivWithin_eq hleft, mfderivWithin_eq_fderivWithin] at hcomp
  ext v
  rw [inChartAt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, inChartAt_apply,
    hleft]
  congr 1
  funext i
  -- The model-space tangent identifications are canonical but not definitionally transparent.
  exact congrArg (fun L ↦ L (v i)) hcomp

/-- Change of preferred chart for exterior differentiation within a manifold subset. The subset
has unique derivatives and accumulates from its interior at the point; it need not be open.
The derivative of the coordinate change is taken within the full model range. -/

theorem extDerivWithin_inChartAt_set_eq [IsManifold I 2 M]
    (φ : RoughForm I M F k) {s : Set M} (hs : UniqueMDiffOn I s) {x₀ x : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hx : (extChartAt I x₀).symm z ∈ (extChartAt I x).source)
    (hys : (extChartAt I x₀).symm z ∈ s)
    (hyc : (extChartAt I x₀).symm z ∈ closure (interior s))
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x)
      ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x ((extChartAt I x₀).symm z))) :
    extDerivWithin (φ.inChartAt x₀) ((extChartAt I x₀).symm ⁻¹' s ∩ range I) z =
      (extDerivWithin (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
        (extChartAt I x ((extChartAt I x₀).symm z))).compContinuousLinearMap
          (fderivWithin ℝ (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z) := by
  -- Restrict to the chart target to obtain unique derivatives at every point of the set.
  -- The chart overlap is then imposed only as a neighbourhood condition at `z`.
  let a : Set E := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' s
  let f : E → E := extChartAt I x ∘ (extChartAt I x₀).symm
  have ha : UniqueDiffOn ℝ a := hs.uniqueDiffOn_target_inter x₀
  have hza : z ∈ a := ⟨hz, hys⟩
  have hac : z ∈ closure (interior a) := by
    simpa only [a, inter_comm, (extChartAt I x₀).right_inv hz] using
      extChartAt_mem_closure_interior hyc ((extChartAt I x₀).map_target hz)
  have hcoord {ζ : E} (hζ : ζ ∈ (extChartAt I x₀).target)
      (hζx : (extChartAt I x₀).symm ζ ∈ (extChartAt I x).source) :
      ContDiffWithinAt ℝ 2 f (range I) ζ := by
    apply contDiffWithinAt_ext_coord_change x x₀
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hζ, hζx⟩
  have hsource : (extChartAt I x₀).symm ⁻¹' (extChartAt I x).source ∈ 𝓝 z :=
    (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (extChartAt_source_mem_nhds' hx)
  have hst : f ⁻¹' ((extChartAt I x).symm ⁻¹' s ∩ range I) ∈ 𝓝[a] z := by
    filter_upwards [nhdsWithin_le_nhds hsource, self_mem_nhdsWithin] with ζ hζx hζa
    exact ⟨by simpa only [f, mem_preimage, Function.comp_apply,
      (extChartAt I x).left_inv hζx] using hζa.2,
      extChartAt_target_subset_range x ((extChartAt I x).map_source hζx)⟩
  have hderiv {ζ : E} (hζ : ζ ∈ a)
      (hζx : (extChartAt I x₀).symm ζ ∈ (extChartAt I x).source) :
      fderivWithin ℝ f a ζ = fderivWithin ℝ f (range I) ζ :=
    fderivWithin_subset (fun _ h ↦ extChartAt_target_subset_range x₀ h.1) (ha ζ hζ)
      ((hcoord hζ.1 hζx).differentiableWithinAt (by norm_num))
  have hpull : φ.inChartAt x₀ =ᶠ[𝓝[a] z] fun ζ ↦
      (φ.inChartAt x (f ζ)).compContinuousLinearMap (fderivWithin ℝ f a ζ) := by
    filter_upwards [nhdsWithin_le_nhds hsource, self_mem_nhdsWithin] with ζ hζx hζa
    rw [hderiv hζa hζx]
    exact φ.inChartAt_eq_compContinuousLinearMap hζa.1 hζx
  have hset : a =ᶠ[𝓝 z] ((extChartAt I x₀).symm ⁻¹' s ∩ range I) := by
    filter_upwards [extChartAt_target_eventuallyEqSet_of_mem hz] with ζ hζ
    simp only [a, mem_inter_iff, hζ, and_comm]
  rw [← extDerivWithin_congr_set hset,
    hpull.extDerivWithin_eq (hpull.self_of_nhdsWithin hza)]
  rw [extDerivWithin_pullback_of_preimage_mem_nhdsWithin (f := f) (s := a) (x := z) hφ
    ((hcoord hz hx).mono (fun _ h ↦ extChartAt_target_subset_range x₀ h.1))
    (by norm_num) ha hac hza hst, hderiv hza hx]
  rfl

/-- Reading the manifold exterior derivative within a subset in any preferred chart gives the
flat exterior derivative of the coordinate expression within the corresponding coordinate set.
Only differentiability in the chart centred at the point is needed. -/

theorem inChartAt_mextDerivWithin [IsManifold I 2 M]
    (φ : RoughForm I M F k) {s : Set M} (hs : UniqueMDiffOn I s) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hys : (extChartAt I x₀).symm z ∈ s)
    (hyc : (extChartAt I x₀).symm z ∈ closure (interior s))
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt ((extChartAt I x₀).symm z))
      ((extChartAt I ((extChartAt I x₀).symm z)).symm ⁻¹' s ∩ range I)
      (extChartAt I ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))) :
    RoughForm.inChartAt (I := I) (mextDerivWithin φ s) x₀ z =
      extDerivWithin (φ.inChartAt x₀) ((extChartAt I x₀).symm ⁻¹' s ∩ range I) z := by
  rw [inChartAt_eq_compContinuousLinearMap _ hz (mem_extChartAt_source _),
    inChartAt_extChartAt_self, mextDerivWithin_def]
  exact (φ.extDerivWithin_inChartAt_set_eq hs hz (mem_extChartAt_source _) hys hyc hφ).symm

/-- Reading the exterior derivative in any preferred chart gives the flat exterior derivative
within the model range. This includes boundary and corner chart points. -/

theorem inChartAt_mextDeriv [IsManifold I 2 M]
    (φ : RoughForm I M F k) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt ((extChartAt I x₀).symm z)) (range I)
      (extChartAt I ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))) :
    (mextDeriv φ).inChartAt x₀ z = extDerivWithin (φ.inChartAt x₀) (range I) z := by
  simpa only [preimage_univ, univ_inter, mextDerivWithin_univ] using
    φ.inChartAt_mextDerivWithin (s := univ) (uniqueMDiffOn_univ (I := I)) hz (mem_univ _)
      (by simp) (by simpa only [preimage_univ, univ_inter] using hφ)

end RoughForm

end
end

/-! ## C. Coordinate continuity of regular differential forms -/

public section

noncomputable section

open Bundle Set
open scoped Manifold Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- On an extended chart target, the form's coordinate expression is exactly its section's
fiber coordinate in the preferred alternating-bundle trivialization. -/

theorem RoughForm.inChartAt_eq_trivializationAt (φ : RoughForm I M F k) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    φ.inChartAt α z =
      (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
        (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
          ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp only [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization]
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, (extChartAt I α).right_inv hz]
  ext v
  rw [RoughForm.inChartAt_apply]
  rfl

/-- Within the model range near the image of the chart centre, the section's fiber coordinate in
the preferred alternating-bundle trivialization is the form's coordinate expression. -/

theorem RoughForm.trivializationAt_snd_eventuallyEq_inChartAt (φ : RoughForm I M F k) (α : M) :
    (fun z ↦ (trivializationAt (E [⋀^Fin k]→L[ℝ] F)
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] F) α
        ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2) =ᶠ[
          𝓝[range I] (extChartAt I α α)] φ.inChartAt α := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) α] with z hz
  exact (φ.inChartAt_eq_trivializationAt α hz).symm

end
end

/-! ## D. Coordinate expressions of actual manifold pullback -/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace RoughForm

variable {E H M E' H' M' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The actual pullback's coefficient in a preferred source chart is obtained from the
within-range derivative of the composite with its inverse chart. -/

theorem inChartAt_mpullback (ω : RoughForm I' M' F k) (f : M → M') (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target)
    (hf : MDifferentiableAt I I' f ((extChartAt I α).symm z)) :
    (mpullback I I' f ω).inChartAt α z =
      (ω (f ((extChartAt I α).symm z))).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I α).symm) (range I) z) := by
  have hd := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, E)) (I' := I) (I'' := I') z hf
    (mdifferentiableWithinAt_extChartAt_symm hz)
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range α hz)
      |>.uniqueMDiffWithinAt)
  ext v
  rw [inChartAt_apply, mpullback_apply]
  have he := congrArg (fun L : E →L[ℝ] TangentSpace I' (f ((extChartAt I α).symm z)) ↦
    ω (f ((extChartAt I α).symm z)) (fun i ↦ L (v i))) hd
  exact he.symm

/-- The within-set pullback of a form along a map `f` from a normed space, at a point `w` sent into
the preferred chart at `c`, is the flat pullback of the coordinate expression of the form in that
chart along the coordinate expression of `f`. -/

theorem mpullbackWithin_eq_compContinuousLinearMap (φ : RoughForm I M F k) {f : E' → M}
    {s : Set E'} {w : E'} (c : M) (hfc : f w ∈ (extChartAt I c).source)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E') I f s w) (hs : UniqueDiffWithinAt ℝ s w) :
    mpullbackWithin 𝓘(ℝ, E') I f s φ w =
      (φ.inChartAt c (extChartAt I c (f w))).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I c ∘ f) s w) := by
  set e := extChartAt I c
  have hpre : f ⁻¹' e.source ∈ 𝓝[s] w :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hfc)
  have hfe : f =ᶠ[𝓝[s] w] e.symm ∘ (e ∘ f) := by
    filter_upwards [hpre] with a ha
    exact (e.left_inv ha).symm
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E') 𝓘(ℝ, E) (e ∘ f) s w :=
    (mdifferentiableAt_extChartAt (by simpa only [e, extChartAt_source] using hfc))
      |>.comp_mdifferentiableWithinAt w hf
  have hrange : (e ∘ f) ⁻¹' range I ∈ 𝓝[s] w := by
    filter_upwards [hpre] with a ha
    exact extChartAt_target_subset_range c (e.map_source ha)
  have hd : mfderivWithin 𝓘(ℝ, E') I f s w =
      (mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e (f w))).comp
        (mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, E) (e ∘ f) s w) := by
    rw [hfe.mfderivWithin_eq (e.left_inv hfc).symm]
    exact mfderivWithin_comp_of_preimage_mem_nhdsWithin w
      (mdifferentiableWithinAt_extChartAt_symm (e.map_source hfc)) hg hrange
      hs.uniqueMDiffWithinAt
  ext v
  have h := inChartAt_apply φ c (e (f w)) (fun i ↦ fderivWithin ℝ (e ∘ f) s w (v i))
  rw [e.left_inv hfc] at h
  rw [mpullbackWithin_apply, hd, mfderivWithin_eq_fderivWithin]
  exact h.symm

variable [IsManifold I' 1 M'] in
/-- The coefficient of the pullback in a preferred source chart `β`, at a chart coordinate `z` whose
image under `f` lies in the preferred chart at `α`, is the flat pullback of the coordinate
expression of the form in the chart at `α` along the derivative of the coordinate expression
of `f`. -/

theorem inChartAt_mpullback_eq_compContinuousLinearMap (ω : RoughForm I' M' F k) {f : M → M'}
    (β : M) (α : M') {z : E} (hz : z ∈ (extChartAt I β).target)
    (hf : MDifferentiableAt I I' f ((extChartAt I β).symm z))
    (hfα : f ((extChartAt I β).symm z) ∈ (extChartAt I' α).source) :
    (mpullback I I' f ω).inChartAt β z =
      (ω.inChartAt α (extChartAt I' α (f ((extChartAt I β).symm z)))).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) z) := by
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E) I' (f ∘ (extChartAt I β).symm) (range I) z :=
    hf.comp_mdifferentiableWithinAt _ (mdifferentiableWithinAt_extChartAt_symm hz)
  have hw : (mpullback I I' f ω).inChartAt β z =
      mpullbackWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I β).symm) (range I) ω z := by
    rw [inChartAt_mpullback ω f β hz hf]
    ext v
    rw [mpullbackWithin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    -- The two sides differ only by unfolding `Function.comp`.
    rfl
  rw [hw, mpullbackWithin_eq_compContinuousLinearMap ω
    (f := f ∘ (extChartAt I β).symm) (s := range I) (w := z) α hfα hg
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range β hz))]
  simp only [Function.comp_apply]

end RoughForm

namespace RoughForm

variable {E H M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

end RoughForm

namespace RoughForm

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {k : ℕ}

end RoughForm

end
end

/-! ## E. Regularity of differential forms in charts -/

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- The alternating-bundle fibre coordinate of a form is its inverse-chart pullback. -/

theorem inCoordinates_eq_inChartAt [IsManifold I 1 M] (φ : RoughForm I M F k)
    {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) :
    ContinuousAlternatingMap.inCoordinates E F x₀ x x₀ x (φ x) =
      φ.inChartAt x₀ (extChartAt I x₀ x) := by
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, inChartAt_apply]
  simp only [Function.comp_apply, ContinuousLinearMap.id_apply]
  rw [TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using hx)]
  -- The model tangent fibre is canonically E; evaluate before identifying the base point.
  change φ x (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm
      (range I) (extChartAt I x₀ x) (v i)) = _
  rw [(extChartAt I x₀).left_inv hx]

/-- A differentiable section has a differentiable coordinate expression in the preferred chart,
with derivatives taken within the inverse image of the subset intersected with the model range. -/

theorem differentiableWithinAt_inChartAt [IsManifold I 1 M]
    (φ : RoughForm I M F k) {s : Set M} {x : M}
    (hφ : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    DifferentiableWithinAt ℝ (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x) := by
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  have hc := (mdifferentiableWithinAt_section I φ).mp hφ
  have hflat := hc.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.comp_def, id_eq] at hflat
  exact hflat.congr_of_eventuallyEq (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))).symm

/-- A section differentiable at `x` has a coordinate expression in the chart centred at `x`
that is differentiable within the model range at the chart image of `x`. -/

theorem differentiableWithinAt_range_inChartAt_of_mdifferentiableAt [IsManifold I 1 M]
    (φ : RoughForm I M F k) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    DifferentiableWithinAt ℝ (φ.inChartAt x) (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    φ.differentiableWithinAt_inChartAt (s := univ) hφ.mdifferentiableWithinAt

/-- Section regularity within a subset implies flat regularity in the chart centred at the
point. The derivative set is the inverse image of the subset intersected with the model range. -/

theorem contDiffWithinAt_inChartAt [IsManifold I 1 M] {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {s : Set M} {x : M}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I)
      (extChartAt I x x) := by
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  rw [contMDiffWithinAt_section_iff, contMDiffWithinAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt] at hφ
  exact hφ.congr_of_eventuallyEq (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x))).symm

/-- A `C^n` section has a `C^n` coordinate expression in the chart centred at `x`, within the
model range at the chart image of `x`. -/

theorem contDiffWithinAt_range_inChartAt_of_contMDiffAt [IsManifold I 1 M] {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    φ.contDiffWithinAt_inChartAt (s := univ) hφ.contMDiffWithinAt

/-- Near the chart point, the coordinate expression of `mextDerivWithin φ s` in the chart centred
at `x` is the flat exterior derivative of the coordinate expression of `φ` within the coordinate
set. The form is `C¹` as a section on `s`, which has unique derivatives and is contained in the
closure of its interior. -/

theorem inChartAt_mextDerivWithin_eventuallyEq [IsManifold I 2 M] (φ : RoughForm I M F k)
    {s : Set M}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) (x : M) :
    RoughForm.inChartAt (I := I) (mextDerivWithin φ s) x
      =ᶠ[𝓝[(extChartAt I x).symm ⁻¹' s ∩ range I] (extChartAt I x x)]
        extDerivWithin (φ.inChartAt x) ((extChartAt I x).symm ⁻¹' s ∩ range I) := by
  filter_upwards [nhdsWithin_mono _ inter_subset_right
    (extChartAt_target_mem_nhdsWithin (I := I) x), self_mem_nhdsWithin] with z hz hzt
  exact φ.inChartAt_mextDerivWithin hs hz hzt.1 (hsc hzt.1)
    ((φ.contDiffWithinAt_inChartAt (hφ _ hzt.1)).differentiableWithinAt one_ne_zero)

end RoughForm

/-- The exterior derivative within a subset costs one derivative: if `φ` is a `C^(n+1)` section on
`s`, then `mextDerivWithin φ s` is a `C^n` section on `s`. The subset has unique derivatives and is
contained in the closure of its interior; it may contain boundary and corner points. -/

theorem contMDiffOn_mextDerivWithin [IsManifold I 2 M] (φ : RoughForm I M F k) {s : Set M}
    {n : WithTop ℕ∞}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (n + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (mextDerivWithin φ s y)) s := by
  intro x hx
  let t : Set E := (extChartAt I x).symm ⁻¹' s ∩ range I
  let a : Set E := (extChartAt I x).symm ⁻¹' s ∩ (extChartAt I x).target
  have hxs : (extChartAt I x).symm (extChartAt I x x) ∈ s := by
    simpa only [extChartAt_to_inv] using hx
  have hta : t =ᶠ[𝓝 (extChartAt I x x)] a := by
    filter_upwards [extChartAt_target_eventuallyEqSet_of_mem (mem_extChartAt_target (I := I) x)]
      with z hz
    simp only [t, a, mem_inter_iff, hz]
  -- The flat exterior derivative is `C^n` on the chart image of `s`, which has unique derivatives.
  have ha : ContDiffWithinAt ℝ n (extDerivWithin (φ.inChartAt x) a) a (extChartAt I x x) :=
    contDiffWithinAt_extDerivWithin ((φ.contDiffWithinAt_inChartAt (hφ x hx)).mono
        (inter_subset_inter_right _ (extChartAt_target_subset_range x)))
      (by simpa only [a, inter_comm] using hs.uniqueDiffOn_target_inter x) le_rfl
      ⟨hxs, mem_extChartAt_target x⟩
  have ht : ContDiffWithinAt ℝ n (extDerivWithin (φ.inChartAt x) t) t (extChartAt I x x) := by
    rw [contDiffWithinAt_congr_set hta]
    refine ha.congr_of_eventuallyEq_of_mem ?_ ⟨hxs, mem_extChartAt_target x⟩
    filter_upwards [nhdsWithin_le_nhds (Filter.Eventually.eventually_nhds hta)] with z hz
    exact extDerivWithin_congr_set hz
  -- Read the section in the bundle chart at `x`; there it is the coordinate expression above.
  rw [contMDiffWithinAt_section_iff, contMDiffWithinAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  refine ht.congr_of_eventuallyEq_of_mem ?_ ⟨hxs, mem_range_self _⟩
  filter_upwards [φ.inChartAt_mextDerivWithin_eventuallyEq (hφ.of_le le_add_self) hs hsc x,
    nhdsWithin_mono _ inter_subset_right (extChartAt_target_mem_nhdsWithin (I := I) x)]
    with z hz hzT
  simp only [Function.comp_apply, FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  rw [RoughForm.inCoordinates_eq_inChartAt _ ((extChartAt I x).map_target hzT),
    (extChartAt I x).right_inv hzT, hz]

/-- The exterior derivative takes `C^p` fixed-coefficient forms to `C^n` forms when `n + 1 ≤ p`,
including infinite regularity, over any model with corners. -/

theorem isSmoothBundleForm_mextDeriv [IsManifold I 2 M] {p n : WithTop ℕ∞}
    (φ : RoughForm I M F k)
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) p φ)
    (hnp : n + 1 ≤ p) :
    IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) n (mextDeriv φ) := by
  rw [isSmoothBundleForm_def] at hφ ⊢
  simp only [← mextDerivWithin_univ, ← contMDiffOn_univ]
  exact contMDiffOn_mextDerivWithin φ (hφ.of_le hnp).contMDiffOn
    (uniqueMDiffOn_univ (I := I)) (by simp)

/-- The exterior derivative of a smooth fixed-coefficient form is smooth. -/

theorem mextDeriv_mem_smoothBundleForms [IsManifold I 2 M] {φ : RoughForm I M F k}
    (hφ : φ ∈ smoothBundleForms I F (Bundle.Trivial M F) k) :
    mextDeriv φ ∈ smoothBundleForms I F (Bundle.Trivial M F) (k + 1) :=
  mem_smoothBundleForms.mpr <| isSmoothBundleForm_mextDeriv (n := ∞) φ
    (mem_smoothBundleForms.mp hφ) (by simp)

section Regularity

/-- In the form's own preferred chart, its section regularity is its coordinate regularity
within the model range at the chart center. -/

theorem IsSmoothForm.contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {n : WithTop ℕ∞}
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) (x : M) :
    ContDiffWithinAt ℝ n (φ.inChartAt x) (range I) (extChartAt I x x) := by
  exact φ.contDiffWithinAt_range_inChartAt_of_contMDiffAt (hφ.contMDiff x)

/-- On a `C²` manifold, the actual exterior derivative read in any preferred chart is the
flat exterior derivative of the original coordinate expression. -/

theorem IsSmoothForm.inChartAt_mextDeriv_eq [IsManifold I 2 M]
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 1 φ) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    (_root_.mextDeriv φ).inChartAt α z = extDerivWithin (φ.inChartAt α) (range I) z :=
  φ.inChartAt_mextDeriv hz
    ((hφ.contDiffWithinAt_inChartAt_self _).differentiableWithinAt one_ne_zero)

/-- Regularity of a form's coordinate expression in its own preferred chart implies pointwise
regularity of its bundle section, including within the full model range at boundary points. -/

theorem contMDiffAt_form_of_contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {r : WithTop ℕ∞} {φ : RoughForm I M F k} {x : M}
    (hφ : ContDiffWithinAt ℝ r (φ.inChartAt x) (range I) (extChartAt I x x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x := by
  rw [contMDiffAt_section_iff x, contMDiffAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  have heq := φ.trivializationAt_snd_eventuallyEq_inChartAt x
  exact hφ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin
    (extChartAt_target_subset_range x (mem_extChartAt_target x)))

/-- Regularity of the coordinate expression in each point's own preferred chart implies
regularity of the differential-form section. -/

theorem IsSmoothForm.of_contDiffWithinAt_inChartAt_self [IsManifold I 1 M]
    {r : WithTop ℕ∞} {φ : RoughForm I M F k}
    (hφ : ∀ x, ContDiffWithinAt ℝ r (φ.inChartAt x) (range I) (extChartAt I x x)) :
    IsSmoothForm I r φ := by
  rw [isSmoothForm_def]
  exact fun x ↦ contMDiffAt_form_of_contDiffWithinAt_inChartAt_self (hφ x)

end Regularity

variable (I) in
/-- The exterior derivative as a real linear map on smooth fixed-coefficient forms. -/

def mextDerivₗ [IsManifold I 2 M] (k : ℕ) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F (k + 1) where
  toFun φ := ⟨mextDeriv φ.1, mextDeriv_mem_smoothBundleForms φ.2⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    apply mextDeriv_add
    · exact RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.1
        (φ.mdifferentiableAt x)
    · exact RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.1
        (ψ.mdifferentiableAt x)
  map_smul' c φ := Subtype.ext (mextDeriv_smul c φ.1)

variable (I) in
/-- The bundled derivative has the usual rough exterior derivative as its underlying form. -/

@[simp]

theorem mextDerivₗ_apply [IsManifold I 2 M] (k : ℕ) (φ : SmoothForm I M F k) :
    (mextDerivₗ I k φ : RoughForm I M F (k + 1)) = mextDeriv φ.1 :=
  (rfl)

namespace SmoothForm

end SmoothForm

end
end

/-! ## F. The exterior derivative squares to zero -/

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} [IsManifold I 2 M]

/-- The exterior derivative within a subset squares to zero for a `C²` section. The subset has
unique derivatives and is contained in the closure of its interior. -/

theorem mextDerivWithin_mextDerivWithin (φ : RoughForm I M F k) {s : Set M}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 2
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    (hs : UniqueMDiffOn I s) (hsc : s ⊆ closure (interior s)) {x : M} (hx : x ∈ s) :
    mextDerivWithin (mextDerivWithin φ s) s x = 0 := by
  let t : Set E := (extChartAt I x).symm ⁻¹' s ∩ range I
  let a : Set E := (extChartAt I x).symm ⁻¹' s ∩ (extChartAt I x).target
  have heq : RoughForm.inChartAt (I := I) (mextDerivWithin φ s) x =ᶠ[𝓝[t] (extChartAt I x x)]
      extDerivWithin (φ.inChartAt x) t :=
    φ.inChartAt_mextDerivWithin_eventuallyEq (hφ.of_le (by norm_num)) hs hsc x
  have hpoint : RoughForm.inChartAt (I := I) (mextDerivWithin φ s) x (extChartAt I x x) =
      extDerivWithin (φ.inChartAt x) t (extChartAt I x x) :=
    heq.self_of_nhdsWithin ⟨by simpa only [mem_preimage, extChartAt_to_inv] using hx,
      mem_range_self _⟩
  have hta : t =ᶠ[𝓝 (extChartAt I x x)] a := by
    filter_upwards [extChartAt_target_eventuallyEqSet_of_mem (mem_extChartAt_target (I := I) x)]
      with z hz
    simp only [t, a, mem_inter_iff, hz]
  rw [mextDerivWithin_def, heq.extDerivWithin_eq hpoint,
    extDerivWithin_extDerivWithin_congr_set hta]
  apply extDerivWithin_extDerivWithin_apply
    ((φ.contDiffWithinAt_inChartAt (hφ x hx)).mono
      (inter_subset_inter_right _ (extChartAt_target_subset_range x))) (by norm_num)
  · simpa only [a, inter_comm] using hs.uniqueDiffOn_target_inter x
  · exact extChartAt_mem_closure_interior (hsc hx) (mem_extChartAt_source x)
  · exact ⟨by simpa only [mem_preimage, extChartAt_to_inv] using hx, mem_extChartAt_target x⟩

/-- The exterior derivative squares to zero on twice continuously differentiable
fixed-coefficient forms, over any model with corners. -/

theorem mextDeriv_mextDeriv (φ : RoughForm I M F k)
    (hφ : IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) 2 φ) :
    mextDeriv (mextDeriv φ) = 0 := by
  simp only [← mextDerivWithin_univ]
  funext x
  exact mextDerivWithin_mextDerivWithin φ ((isSmoothBundleForm_def 2 φ).mp hφ).contMDiffOn
    (uniqueMDiffOn_univ (I := I))
    (by simp) (mem_univ x)

/-- In particular, the second exterior derivative of a bundled smooth form vanishes. -/

@[simp]

theorem SmoothForm.mextDeriv_mextDeriv (φ : SmoothForm I M F k) :
    mextDeriv (mextDeriv φ.1) = 0 := by
  have hφ : IsSmoothBundleForm (I := I) (F := F) (V := Trivial M F) 2 φ.1 := by
    rw [isSmoothBundleForm_def]
    exact φ.contMDiff.of_le (by simp)
  exact _root_.mextDeriv_mextDeriv φ.1 hφ

end
end
