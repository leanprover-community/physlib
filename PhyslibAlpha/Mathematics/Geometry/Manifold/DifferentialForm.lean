/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.LocallyConvex.WithSeminorms
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.IsManifold.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# Differential forms and the exterior derivative on manifolds

Pullback, differentiability, the exterior derivative `DifferentialForm.mextDeriv`, its naturality
under smooth maps, and Cartan's vector-field formula for one-forms on manifolds with values in any
normable Hausdorff topological vector space.

## i. Overview

A differential `n`-form on a manifold `M` modelled on `I : ModelWithCorners 𝕜 E H` with values
in a topological vector space `V` is represented directly as a dependent function
`ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] V`, mirroring Mathlib's representation of
vector fields `∀ x : M, TangentSpace I x` and normed-space differential forms
`E → E [⋀^Fin n]→L[𝕜] F`. Functions `g : M → V` are viewed as `0`-forms via
`DifferentialForm.ofFun`, and linear-map families `α : ∀ x, TangentSpace I x →L[𝕜] V` as
`1`-forms via `DifferentialForm.ofLinear`.

Pullback along an arbitrary map `f : M → M'` is defined pointwise by precomposing with
`mfderiv I I' f x`. Pushing a form into the extended chart `extChartAt I x₀` via
`DifferentialForm.chartPullback I ω x₀ : E → E [⋀^Fin n]→L[𝕜] V` gives a form on the model space
`E`. When the target `F` is a normable Hausdorff space (`[IsNormableSpace 𝕜 F] [T2Space F]`) —
covering both normed spaces and fixed tangent spaces such as `GroupLieAlgebra I G` —
`DifferentialForm.MDiffFormAt` depends only on the topology. We choose a compatible norm locally
to use Mathlib's `extDerivWithin`; its alternating sum is independent of that choice
(`DifferentialForm.mextDeriv_def`).

When a one-form `α` is `C^n` (`3 ≤ n`) as a map on the tangent bundle `v ↦ α v.proj v.snd`,
extracting `α` as the fiber partial derivative at the zero section establishes
`MDiffFormAt I (ofLinear α) x₀` (for both normed and fixed tangent-space targets).

The manifold exterior derivative `DifferentialForm.mextDeriv I ω x₀` applies Mathlib's
`extDerivWithin` to `chartPullback I ω x₀` on `range I` and pulls the result back along
`mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀`. On normed spaces it reduces to `extDeriv`. It is
local, linear, commutes with post-composition by constant continuous linear maps, is natural under
`C^2` pullbacks (`DifferentialForm.mextDeriv_mpullback`), and satisfies Cartan's formula
`dω(V, W) = d(ω W)(V) − d(ω V)(W) − ω([V, W])` on differentiable vector fields
(`DifferentialForm.mextDeriv_apply_vectorField_one`).

## ii. Key results

- `DifferentialForm.ofFun` and `DifferentialForm.ofLinear` : view functions and continuous linear
  map families on `TangentSpace I` as differential `0`-forms and `1`-forms.
- `DifferentialForm.mpullback` : pullback of a differential `n`-form along a map between
  manifolds.
- `DifferentialForm.chartPullback`, `DifferentialForm.MDiffFormAt`,
  `DifferentialForm.mdiffFormAt_ofLinear_of_contMDiff`, and
  `DifferentialForm.mdiffFormAt_ofLinear_of_contMDiff_tangentSpace` : chart representation,
  differentiability at a point, and smoothness bridges from tangent-bundle maps.
- `DifferentialForm.mextDeriv`, `DifferentialForm.mextDeriv_eq_extDeriv`, and
  `DifferentialForm.mextDeriv_add` : the exterior derivative on a manifold, its additivity, and
  agreement with `extDeriv` on normed spaces.
- `DifferentialForm.mextDeriv_comp_clm` and
  `DifferentialForm.mextDeriv_ofLinear_prod_base_vertical` : compatibility with constant linear
  maps and the mixed derivative on a product manifold.
- `DifferentialForm.mextDeriv_mpullback` : naturality of `mextDeriv` under pullbacks.
- `DifferentialForm.mextDeriv_apply_vectorField_one` : Cartan's vector-field formula for `1`-forms.

## iii. Table of contents

- A. Pullback of differential forms, zero-forms, and one-forms
- B. Chart pullback and differentiability of differential forms
- C. The exterior derivative on manifolds
- D. Naturality under pullback
- E. Cartan's vector-field formula for one-forms

## iv. References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter I, §3.
-/

@[expose] public section

open Bundle Filter Function Set
open scoped Manifold Topology

noncomputable section

namespace DifferentialForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-!
## A. Pullback of differential forms, zero-forms, and one-forms
-/

section Pullback

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module 𝕜 V]

variable (I) in
/-- View a function `g : M → V` as a differential `0`-form on `M`. -/
def ofFun (g : M → V) (x : M) : TangentSpace I x [⋀^Fin 0]→L[𝕜] V :=
  ContinuousAlternatingMap.constOfIsEmpty 𝕜 (TangentSpace I x) (Fin 0) (g x)

@[simp]
lemma ofFun_apply (g : M → V) (x : M) (v : Fin 0 → TangentSpace I x) :
    ofFun I g x v = g x := rfl

variable (I) in
/-- View a family of continuous linear maps on `TangentSpace I` as a differential `1`-form. -/
def ofLinear (α : ∀ x : M, TangentSpace I x →L[𝕜] V) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[𝕜] V :=
  ContinuousAlternatingMap.ofSubsingleton 𝕜 (TangentSpace I x) V (0 : Fin 1) (α x)

@[simp]
lemma ofLinear_apply (α : ∀ x : M, TangentSpace I x →L[𝕜] V) (x : M)
    (v : Fin 1 → TangentSpace I x) : ofLinear I α x v = α x (v 0) := rfl

variable (I I') in
/-- Pullback of a differential `n`-form on `M'` along `f : M → M'`. -/
def mpullback {n : ℕ} (f : M → M') (ω : ∀ y : M', TangentSpace I' y [⋀^Fin n]→L[𝕜] V)
    (x : M) : TangentSpace I x [⋀^Fin n]→L[𝕜] V :=
  (ω (f x)).compContinuousLinearMap (mfderiv I I' f x)

@[simp]
lemma mpullback_apply {n : ℕ} (f : M → M')
    (ω : ∀ y : M', TangentSpace I' y [⋀^Fin n]→L[𝕜] V) (x : M)
    (v : Fin n → TangentSpace I x) :
    mpullback I I' f ω x v = ω (f x) (fun i => mfderiv I I' f x (v i)) := rfl

end Pullback

/-!
## B. Chart pullback and differentiability of differential forms
-/

section ChartPullback

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module 𝕜 V]

variable (I) in
/-- Representation of a differential `n`-form `ω` in the extended chart `extChartAt I x₀`, as a
differential `n`-form on the model space `E`. -/
def chartPullback {n : ℕ} (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] V)
    (x₀ : M) (y : E) : E [⋀^Fin n]→L[𝕜] V :=
  (ω ((extChartAt I x₀).symm y)).compContinuousLinearMap
    ((mfderiv[range I] (extChartAt I x₀).symm y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

@[simp]
lemma chartPullback_apply {n : ℕ} (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] V)
    (x₀ : M) (y : E) (v : Fin n → E) :
    chartPullback I ω x₀ y v =
      ω ((extChartAt I x₀).symm y)
        (fun i => mfderiv[range I] (extChartAt I x₀).symm y
          ((NormedSpace.fromTangentSpace y).symm (v i))) :=
  rfl

lemma chartPullback_ofLinear_apply (α : ∀ x : M, TangentSpace I x →L[𝕜] V) (x₀ : M) (y : E)
    (v : TangentSpace 𝓘(𝕜, E) y) :
    chartPullback I (ofLinear I α) x₀ y ![v] =
      α ((extChartAt I x₀).symm y) (mfderiv[range I] (extChartAt I x₀).symm y v) :=
  rfl

/-- In a product chart, a one-form acts on the two tangent vectors transformed by the
inverse charts of the respective factors. -/
lemma chartPullback_ofLinear_prod_apply [IsManifold I 1 M] [IsManifold I' 1 M']
    (α : ∀ z : M × M', TangentSpace (I.prod I') z →L[𝕜] V) (x : M) (x' : M')
    {y : E} {y' : E'} (hy : y ∈ (extChartAt I x).target) (hy' : y' ∈ (extChartAt I' x').target)
    (v : TangentSpace 𝓘(𝕜, E) y) (v' : TangentSpace 𝓘(𝕜, E') y') :
    chartPullback (I.prod I') (ofLinear (I.prod I') α) (x, x') (y, y') ![(v, v')] =
      α ((extChartAt I x).symm y, (extChartAt I' x').symm y')
        (mfderiv[range I] (extChartAt I x).symm y v,
          mfderiv[range I'] (extChartAt I' x').symm y' v') := by
  have h := mfderivWithin_prodMap (p := (y, y'))
    (mdifferentiableWithinAt_extChartAt_symm hy) (mdifferentiableWithinAt_extChartAt_symm hy')
    (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range x hy)).uniqueMDiffWithinAt
    (I'.uniqueDiffOn.uniqueDiffWithinAt
      (extChartAt_target_subset_range x' hy')).uniqueMDiffWithinAt
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  refine (chartPullback_ofLinear_apply α (x, x') (y, y') (v, v')).trans ?_
  rw [extChartAt_prod, ModelWithCorners.range_prod]
  exact congrArg (α _) (DFunLike.congr_fun h (v, v'))

@[simp]
lemma chartPullback_normedSpace {n : ℕ} (ω : E → E [⋀^Fin n]→L[𝕜] V) (x₀ : E) :
    chartPullback 𝓘(𝕜, E) ω x₀ = ω := by
  ext y v
  have h : ∀ w : E, mfderiv[range 𝓘(𝕜, E)] (extChartAt 𝓘(𝕜, E) x₀).symm y w = w := by
    intro w
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, mfderivWithin_univ, mfderiv_id]
    rfl
  exact congrArg (ω y) (funext fun i => h _)

private lemma chartPullback_eventuallyEq_of_eventuallyEq {n : ℕ}
    {ω₁ ω₂ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] V} {x₀ : M}
    (h : ∀ᶠ x in 𝓝 x₀, ω₁ x = ω₂ x) :
    chartPullback I ω₁ x₀ =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)]
      chartPullback I ω₂ x₀ := by
  have hpre : ∀ᶠ y in 𝓝 (extChartAt I x₀ x₀),
      ω₁ ((extChartAt I x₀).symm y) = ω₂ ((extChartAt I x₀).symm y) :=
    (continuousAt_extChartAt_symm x₀).eventually (by simpa using h)
  filter_upwards [nhdsWithin_le_nhds hpre] with y hy
  simp only [chartPullback]
  rw [hy]

end ChartPullback

variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsNormableSpace 𝕜 F] [T2Space F]
  {F' : Type*} [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']
  [IsNormableSpace 𝕜 F'] [T2Space F']

section Differentiability

variable (I) in
/-- A differential `n`-form `ω` with values in a normable Hausdorff space is differentiable at `x₀`
if its chart pullback `chartPullback I ω x₀` is differentiable within `range I` at
`extChartAt I x₀ x₀`. -/
def MDiffFormAt {n : ℕ} (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F)
    (x₀ : M) : Prop := by
  letI := IsNormableSpace.toNormedSpace 𝕜 F
  letI := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  exact DifferentiableWithinAt 𝕜 (chartPullback I ω x₀) (range I) (extChartAt I x₀ x₀)

lemma mdiffFormAt_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] G} {x₀ : M} :
    MDiffFormAt I ω x₀ ↔
      DifferentiableWithinAt 𝕜 (chartPullback I ω x₀) (range I) (extChartAt I x₀ x₀) :=
  Iff.rfl

/-- A differentiable map into a normed space is a differentiable `0`-form. -/
lemma mdiffFormAt_ofFun_of_mdifferentiableAt {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {g : M → G} {x₀ : M} (hg : MDifferentiableAt I 𝓘(𝕜, G) g x₀) :
    MDiffFormAt I (ofFun I g) x₀ :=
  mdiffFormAt_iff.2 <|
    (ContinuousAlternatingMap.constOfIsEmptyLIE 𝕜 E G (Fin 0)).toContinuousLinearEquiv
      |>.differentiableAt.comp_differentiableWithinAt _ hg.hasMFDerivAt.2.differentiableWithinAt

/-- On a normed space `E`, `MDiffFormAt` is ordinary differentiability. -/
lemma mdiffFormAt_normedSpace_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}
    {ω : E → E [⋀^Fin n]→L[𝕜] G} {x₀ : E} :
    MDiffFormAt 𝓘(𝕜, E) ω x₀ ↔ DifferentiableAt 𝕜 ω x₀ := by
  have hr : range (𝓘(𝕜, E) : E → E) = univ := by rw [modelWithCornersSelf_coe, range_id]
  exact (mdiffFormAt_iff (I := 𝓘(𝕜, E)) (ω := ω) (x₀ := x₀)).trans
    ((Iff.of_eq (congrArg₂ (fun f s => DifferentiableWithinAt 𝕜 f s x₀)
      (chartPullback_normedSpace ω x₀) hr)).trans differentiableWithinAt_univ)

lemma MDiffFormAt.comp_clm {n : ℕ}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (L : F →L[𝕜] F') (h : MDiffFormAt I ω x₀) :
    MDiffFormAt I (fun x => L.compContinuousAlternatingMap (ω x)) x₀ := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  let := IsNormableSpace.toNormedSpace 𝕜 F'
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F'
  let compL := ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E F F' (Fin n) L
  have heq : chartPullback I (fun x => L.compContinuousAlternatingMap (ω x)) x₀ =
      compL ∘ chartPullback I ω x₀ := by
    ext y v; rfl
  change DifferentiableWithinAt 𝕜 _ (range I) (extChartAt I x₀ x₀)
  rw [heq]
  exact compL.differentiableAt.comp_differentiableWithinAt _ h

lemma MDiffFormAt.congr_nhds {n : ℕ}
    {ω₁ ω₂ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (h₁ : MDiffFormAt I ω₁ x₀) (h : ∀ᶠ x in 𝓝 x₀, ω₁ x = ω₂ x) :
    MDiffFormAt I ω₂ x₀ := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  have heq := (chartPullback_eventuallyEq_of_eventuallyEq h).symm
  exact h₁.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)))

section NormedSmoothness

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The chart expression `(y, v) ↦ α (φ⁻¹ y) (dφ⁻¹_y v)` of a `C^r` one-form, with the derivative of
`φ⁻¹` taken within the chart target. -/
private lemma contDiffWithinAt_chartEval_target {r n : WithTop ℕ∞}
    [IsManifold I 1 M] [IsManifold I n M] (hrn : r + 1 ≤ n)
    (α : ∀ x : M, TangentSpace I x →L[𝕜] G)
    (hα : ContMDiff I.tangent 𝓘(𝕜, G) r (fun v : TangentBundle I M => α v.proj v.snd))
    (x₀ : M) :
    ContDiffWithinAt 𝕜 r
      (fun p : E × E => α ((extChartAt I x₀).symm p.1)
        (mfderiv[(extChartAt I x₀).target] (extChartAt I x₀).symm p.1 p.2))
      ((extChartAt I x₀).target ×ˢ univ) (extChartAt I x₀ x₀, 0) := by
  have hsymm :
      ContMDiffOn 𝓘(𝕜, E) I (r + 1) (extChartAt I x₀).symm (extChartAt I x₀).target :=
    (contMDiffOn_extChartAt_symm (n := n) x₀).of_le hrn
  have huniq : UniqueMDiffOn 𝓘(𝕜, E) (extChartAt I x₀).target := by
    have h := UniqueMDiffOn.uniqueDiffOn_target_inter (I := I) (s := univ) uniqueMDiffOn_univ x₀
    simpa [preimage_univ, inter_univ] using h.uniqueMDiffOn
  have htm : ContMDiffOn 𝓘(𝕜, E).tangent I.tangent r
      (tangentMapWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (extChartAt I x₀).target)
      ((Bundle.TotalSpace.proj : TangentBundle 𝓘(𝕜, E) E → E) ⁻¹'
        (extChartAt I x₀).target) :=
    hsymm.contMDiffOn_tangentMapWithin le_rfl huniq
  have hpair : ContMDiff 𝓘(𝕜, E × E) 𝓘(𝕜, E).tangent r
      (fun p : E × E => (TotalSpace.mk' E p.1 p.2 : TangentBundle 𝓘(𝕜, E) E)) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hcomp : ContMDiffWithinAt 𝓘(𝕜, E × E) 𝓘(𝕜, G) r
      (fun p : E × E => α ((extChartAt I x₀).symm p.1)
        (mfderiv[(extChartAt I x₀).target] (extChartAt I x₀).symm p.1 p.2))
      ((extChartAt I x₀).target ×ˢ univ) (extChartAt I x₀ x₀, 0) :=
    (hα.contMDiffAt (x := tangentMapWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm
      (extChartAt I x₀).target ⟨extChartAt I x₀ x₀, 0⟩)).comp_contMDiffWithinAt
      (extChartAt I x₀ x₀, 0)
      (ContMDiffWithinAt.comp (extChartAt I x₀ x₀, 0) (htm _ (mem_extChartAt_target x₀))
        (hpair (extChartAt I x₀ x₀, 0)).contMDiffWithinAt
        (show MapsTo (fun p : E × E => (TotalSpace.mk' E p.1 p.2 : TangentBundle 𝓘(𝕜, E) E))
          ((extChartAt I x₀).target ×ˢ univ)
          ((Bundle.TotalSpace.proj : TangentBundle 𝓘(𝕜, E) E → E) ⁻¹'
            (extChartAt I x₀).target)
          from fun p hp => hp.1))
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 hcomp

private lemma contDiffWithinAt_chartEval_of_contMDiff {r n : WithTop ℕ∞}
    [IsManifold I 1 M] [IsManifold I n M] (hrn : r + 1 ≤ n)
    (α : ∀ x : M, TangentSpace I x →L[𝕜] G)
    (hα : ContMDiff I.tangent 𝓘(𝕜, G) r (fun v : TangentBundle I M => α v.proj v.snd))
    (x₀ : M) :
    ContDiffWithinAt 𝕜 r
      (fun p : E × E => α ((extChartAt I x₀).symm p.1)
        (mfderiv[range I] (extChartAt I x₀).symm p.1
          ((NormedSpace.fromTangentSpace p.1).symm p.2)))
      (range I ×ˢ univ) (extChartAt I x₀ x₀, 0) := by
  have hcd := contDiffWithinAt_chartEval_target hrn α hα x₀
  have hset :
      ((extChartAt I x₀).target ×ˢ (univ : Set E)) =ᶠ[𝓝 (extChartAt I x₀ x₀, 0)]
        (range I ×ˢ (univ : Set E)) := by
    rw [EventuallyEqSet, nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod (extChartAt_target_eventuallyEqSet (I := I) (x := x₀))
      Filter.univ_mem] with p hp
    simpa [mem_prod] using hp.1
  refine (hcd.congr_set hset).congr_of_eventuallyEq ?_ ?_
  · have hmem : (extChartAt I x₀).target ×ˢ (univ : Set E) ∈
        𝓝[range I ×ˢ univ] (extChartAt I x₀ x₀, (0 : E)) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod (extChartAt_target_mem_nhdsWithin x₀) Filter.univ_mem
    filter_upwards [hmem] with p hp
    have hset_p : (extChartAt I x₀).target =ᶠ[𝓝 p.1] range I := by
      have h := extChartAt_target_eventuallyEqSet' (I := I) (x := x₀)
        ((extChartAt I x₀).map_target hp.1)
      rwa [(extChartAt I x₀).right_inv hp.1] at h
    exact congrArg (α _) (DFunLike.congr_fun (mfderivWithin_congr_set hset_p.symm) p.2)
  · exact congrArg (α _) (DFunLike.congr_fun
      (mfderivWithin_congr_set (extChartAt_target_eventuallyEqSet (I := I) (x := x₀)).symm) 0)

private lemma differentiableWithinAt_of_contDiffWithinAt_apply {r : WithTop ℕ∞}
    {s : Set E} {y₀ : E} {β : E → E →L[𝕜] G} (hr : 2 ≤ r) (hs : UniqueDiffOn 𝕜 s)
    (hy₀ : y₀ ∈ s)
    (hΦ : ContDiffWithinAt 𝕜 r (fun p : E × E => β p.1 p.2) (s ×ˢ univ) (y₀, 0)) :
    DifferentiableWithinAt 𝕜 β s y₀ := by
  let Φ : E × E → G := fun p => β p.1 p.2
  have hu : UniqueDiffOn 𝕜 (s ×ˢ (univ : Set E)) := hs.prod uniqueDiffOn_univ
  have hfderiv_cd :
      ContDiffWithinAt 𝕜 1 (fderivWithin 𝕜 Φ (s ×ˢ univ)) (s ×ˢ univ) (y₀, 0) :=
    hΦ.fderivWithin_right hu (by exact_mod_cast hr) ⟨hy₀, mem_univ _⟩
  have hmaps : MapsTo (fun y : E => (y, (0 : E))) s (s ×ˢ univ) :=
    fun y hy => ⟨hy, mem_univ _⟩
  have hdiff_D : DifferentiableWithinAt 𝕜
      (fun y : E =>
        (fderivWithin 𝕜 Φ (s ×ˢ univ) (y, 0)).comp (ContinuousLinearMap.inr 𝕜 E E))
      s y₀ := by
    let post : (E × E →L[𝕜] G) →L[𝕜] (E →L[𝕜] G) :=
      (ContinuousLinearMap.compL 𝕜 E (E × E) G).flip (ContinuousLinearMap.inr 𝕜 E E)
    have h12 := (hfderiv_cd.differentiableWithinAt one_ne_zero).comp y₀
      (differentiableWithinAt_id.prodMk (differentiableWithinAt_const 0)) hmaps
    exact post.differentiableAt.comp_differentiableWithinAt _ h12
  have hΦ_diff :
      ∀ᶠ y in 𝓝[s] y₀, DifferentiableWithinAt 𝕜 Φ (s ×ˢ univ) (y, 0) := by
    have hΦ1 : ContDiffWithinAt 𝕜 1 Φ (s ×ˢ univ) (y₀, 0) :=
      hΦ.of_le (le_trans (by norm_num) hr)
    have hev := hΦ1.eventually (by simp)
    rw [insert_eq_of_mem (show (y₀, (0 : E)) ∈ s ×ˢ univ from ⟨hy₀, mem_univ _⟩)] at hev
    exact (continuousWithinAt_id.prodMk continuousWithinAt_const).tendsto_nhdsWithin hmaps
      (hev.mono fun p hp => hp.differentiableWithinAt one_ne_zero)
  have hβ_eq : ∀ y ∈ s, DifferentiableWithinAt 𝕜 Φ (s ×ˢ univ) (y, 0) →
      β y =
        (fderivWithin 𝕜 Φ (s ×ˢ univ) (y, 0)).comp (ContinuousLinearMap.inr 𝕜 E E) := by
    intro y hy hd
    have hcomp := hd.hasFDerivWithinAt.comp_hasFDerivAt (0 : E)
      ((hasFDerivAt_const y (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
      (Eventually.of_forall fun v => ⟨hy, mem_univ v⟩)
    exact (β y).hasFDerivAt.unique hcomp
  exact hdiff_D.congr_of_eventuallyEq
    ((hΦ_diff.and self_mem_nhdsWithin).mono fun y ⟨hd, hy⟩ => hβ_eq y hy hd)
    (hβ_eq y₀ hy₀ (hΦ.differentiableWithinAt (ne_of_gt (lt_of_lt_of_le (by norm_num) hr))))

/-- Smoothness bridge for one-forms: on a `C^n` manifold with `3 ≤ n` (in particular a smooth
one), if `α : ∀ x, TangentSpace I x →L[𝕜] G` is `C^n` as a map `TangentBundle I M → G`, then
`ofLinear I α` is a differentiable `1`-form at every point. -/
lemma mdiffFormAt_ofLinear_of_contMDiff {n : WithTop ℕ∞} [IsManifold I 1 M] [IsManifold I n M]
    (hn : 3 ≤ n)
    (α : ∀ x : M, TangentSpace I x →L[𝕜] G)
    (hα : ContMDiff I.tangent 𝓘(𝕜, G) n (fun v : TangentBundle I M => α v.proj v.snd))
    (x₀ : M) : MDiffFormAt I (ofLinear I α) x₀ := by
  rw [mdiffFormAt_iff]
  let β : E → E →L[𝕜] G := fun y =>
    (α ((extChartAt I x₀).symm y)).comp
      ((mfderiv[range I] (extChartAt I x₀).symm y).comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)
  have hβ_diff : DifferentiableWithinAt 𝕜 β (range I) (extChartAt I x₀ x₀) :=
    differentiableWithinAt_of_contDiffWithinAt_apply le_rfl I.uniqueDiffOn
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))
      (contDiffWithinAt_chartEval_of_contMDiff (r := 2) (n := n) (by norm_num [hn]) α
        (hα.of_le (le_trans (by norm_num) hn)) x₀)
  have heq : chartPullback I (ofLinear I α) x₀ =
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := G) (0 : Fin 1) ∘ β := by
    ext y v; rfl
  rw [heq]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := G)
    (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp_differentiableWithinAt _ hβ_diff

end NormedSmoothness

/-- Smoothness bridge for one-forms taking values in a fixed tangent space `TangentSpace I' y₀`
(such as `GroupLieAlgebra I' G`): if `α` is `C^n` (`3 ≤ n`) into `TangentBundle I' M'` over `y₀`,
then `ofLinear I α` is a differentiable `1`-form at every point. -/
lemma mdiffFormAt_ofLinear_of_contMDiff_tangentSpace {n : WithTop ℕ∞}
    [IsManifold I 1 M] [IsManifold I n M] [IsManifold I' 1 M'] (hn : 3 ≤ n)
    {y₀ : M'} {α : ∀ x : M, TangentSpace I x →L[𝕜] TangentSpace I' y₀}
    (hα : ContMDiff I.tangent I'.tangent n
      (fun v : TangentBundle I M => TotalSpace.mk' E' y₀ (α v.proj v.snd))) (x₀ : M) :
    MDiffFormAt I (ofLinear I α) x₀ := by
  have hE' : ContMDiff I.tangent 𝓘(𝕜, E') n
      (fun v : TangentBundle I M => tangentSpaceCastModel I' y₀ (α v.proj v.snd)) := fun v₀ => by
    have h := (contMDiffAt_totalSpace_iff.1 (hα v₀)).2
    rwa [show (fun v : TangentBundle I M => (trivializationAt E' (TangentSpace I') y₀
        (TotalSpace.mk' E' y₀ (α v.proj v.snd))).2) = fun v => tangentSpaceCastModel I' y₀
        (α v.proj v.snd) from funext fun v => (tangentBundleCore I' M').coordChange_self
        (achart H' y₀) y₀ (mem_achart_source H' y₀) (α v.proj v.snd)] at h
  exact (mdiffFormAt_ofLinear_of_contMDiff (I := I) hn _ hE' x₀).comp_clm
    (tangentSpaceCastModel I' y₀).symm.toContinuousLinearMap

private lemma fderivWithin_writtenInExtChartAt_eq [IsManifold I 1 M] [IsManifold I' 1 M']
    {f : M → M'} {x₀ : M} {y : E} (hyt : y ∈ (extChartAt I x₀).target)
    (hfy : MDifferentiableAt I I' f ((extChartAt I x₀).symm y))
    (hsrc : f ((extChartAt I x₀).symm y) ∈ (extChartAt I' (f x₀)).source) :
    fderivWithin 𝕜 (extChartAt I' (f x₀) ∘ f ∘ (extChartAt I x₀).symm) (range I) y =
      ((NormedSpace.fromTangentSpace
        (extChartAt I' (f x₀) (f ((extChartAt I x₀).symm y)))).toContinuousLinearMap).comp
        ((mfderiv I' 𝓘(𝕜, E') (extChartAt I' (f x₀)) (f ((extChartAt I x₀).symm y))).comp
          ((mfderiv I I' f ((extChartAt I x₀).symm y)).comp
            ((mfderiv[range I] (extChartAt I x₀).symm y).comp
              (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap))) := by
  let F_c : E → E' := extChartAt I' (f x₀) ∘ f ∘ (extChartAt I x₀).symm
  have hsrc_chart : f ((extChartAt I x₀).symm y) ∈ (chartAt H' (f x₀)).source := by
    simpa using hsrc
  have h1 : MDifferentiableAt I 𝓘(𝕜, E')
      (extChartAt I' (f x₀) ∘ f) ((extChartAt I x₀).symm y) :=
    (mdifferentiableAt_extChartAt hsrc_chart).comp _ hfy
  have h2 : MDifferentiableWithinAt 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) y :=
    mdifferentiableWithinAt_extChartAt_symm hyt
  have hm : mfderiv[range I] F_c y =
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' (f x₀)) (f ((extChartAt I x₀).symm y))).comp
        ((mfderiv I I' f ((extChartAt I x₀).symm y)).comp
          (mfderiv[range I] (extChartAt I x₀).symm y)) := by
    have huniq : UniqueMDiffWithinAt 𝓘(𝕜, E) (range I) y :=
      (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range x₀ hyt))
        |>.uniqueMDiffWithinAt
    dsimp only [F_c]
    rw [← Function.comp_assoc, mfderiv_comp_mfderivWithin y h1 h2 huniq,
      mfderiv_comp _ (mdifferentiableAt_extChartAt hsrc_chart) hfy,
      ContinuousLinearMap.comp_assoc]
  ext v
  have hmv := congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm v)) hm
  have hfw : mfderiv[range I] F_c y ((NormedSpace.fromTangentSpace y).symm v) =
      (NormedSpace.fromTangentSpace (F_c y)).symm (fderivWithin 𝕜 F_c (range I) y v) := by
    rw [mfderivWithin_eq_fderivWithin]; simp
  rw [hfw] at hmv
  have hmv' := congrArg (NormedSpace.fromTangentSpace (F_c y)) hmv
  rw [ContinuousLinearEquiv.apply_symm_apply] at hmv'
  exact hmv'

omit [IsNormableSpace 𝕜 F] [T2Space F] in
private lemma chartPullback_mpullback_eventuallyEq {n : ℕ} {r : WithTop ℕ∞}
    [IsManifold I (minSmoothness 𝕜 2) M] [IsManifold I' (minSmoothness 𝕜 2) M']
    {f : M → M'} {ω : ∀ y : M', TangentSpace I' y [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (hf : ContMDiffAt I I' r f x₀) (hr : minSmoothness 𝕜 2 ≤ r) :
    let F_c : E → E' := extChartAt I' (f x₀) ∘ f ∘ (extChartAt I x₀).symm
    chartPullback I (mpullback I I' f ω) x₀ =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)]
      fun y => (chartPullback I' ω (f x₀) (F_c y)).compContinuousLinearMap
        (fderivWithin 𝕜 F_c (range I) y) := by
  intro F_c
  have h12 : (1 : WithTop ℕ∞) ≤ minSmoothness 𝕜 2 :=
    le_trans (by norm_num) (le_minSmoothness (𝕜 := 𝕜) (n := 2))
  have hf_diff : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt I I' f x := by
    obtain ⟨u, huo, hx₀u, hfu⟩ :=
      ((hf.of_le hr).contMDiffWithinAt (s := univ)).contMDiffOn' h12 (by simp)
    rw [insert_eq_of_mem (mem_univ _), univ_inter] at hfu
    exact Filter.mem_of_superset (huo.mem_nhds hx₀u) fun x hx =>
      (hfu.contMDiffAt (huo.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hf_src : ∀ᶠ x in 𝓝 x₀, f x ∈ (extChartAt I' (f x₀)).source :=
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x₀))
  have hc_symm : Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x₀)) (𝓝 x₀) := by
    simpa [extChartAt_to_inv] using (continuousAt_extChartAt_symm x₀).tendsto
  filter_upwards [nhdsWithin_le_nhds (hc_symm.eventually (hf_diff.and hf_src)),
    extChartAt_target_mem_nhdsWithin x₀] with y ⟨hfy, hsrc⟩ hyt
  have hcomp_deriv := fderivWithin_writtenInExtChartAt_eq hyt hfy hsrc
  have hleft : (extChartAt I' (f x₀)).symm (F_c y) = f ((extChartAt I x₀).symm y) :=
    (extChartAt I' (f x₀)).left_inv hsrc
  have hinv : ∀ w : E', mfderiv[range I'] (extChartAt I' (f x₀)).symm (F_c y)
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' (f x₀)) (f ((extChartAt I x₀).symm y)) w) = w :=
    fun w => congrArg (fun L => L w) (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hsrc)
  have hvec : ∀ w : E, mfderiv[range I'] (extChartAt I' (f x₀)).symm (F_c y)
      (fderivWithin 𝕜 F_c (range I) y w) =
      mfderiv I I' f ((extChartAt I x₀).symm y) (mfderiv[range I] (extChartAt I x₀).symm y w) :=
    fun w => (congrArg _ (congrArg (fun L => L w) hcomp_deriv)).trans (hinv _)
  ext v
  exact (congrArg (fun z => ω z _) hleft.symm).trans
    (congrArg (ω _) (funext fun i => hvec (v i)).symm)

/-- Pullback of a differentiable form along a `C^2` map is differentiable. -/
lemma MDiffFormAt.mpullback {n : ℕ} {r : WithTop ℕ∞}
    [IsManifold I (minSmoothness 𝕜 2) M] [IsManifold I' (minSmoothness 𝕜 2) M']
    {f : M → M'} {ω : ∀ y : M', TangentSpace I' y [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (hω : MDiffFormAt I' ω (f x₀)) (hf : ContMDiffAt I I' r f x₀)
    (hr : minSmoothness 𝕜 2 ≤ r) :
    MDiffFormAt I (DifferentialForm.mpullback I I' f ω) x₀ := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  let F_c : E → E' := extChartAt I' (f x₀) ∘ f ∘ (extChartAt I x₀).symm
  have heq := chartPullback_mpullback_eventuallyEq (ω := ω) hf hr
  have hx0 : extChartAt I x₀ x₀ ∈ range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  have hFc_cd : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) F_c (range I) (extChartAt I x₀ x₀) :=
    (contMDiffAt_iff.1 (hf.of_le hr)).2
  have hω' : DifferentiableWithinAt 𝕜 (chartPullback I' ω (f x₀)) (range I')
      (extChartAt I' (f x₀) (f x₀)) := hω
  have hω'_comp : DifferentiableWithinAt 𝕜 (fun y => chartPullback I' ω (f x₀) (F_c y))
      (range I) (extChartAt I x₀ x₀) :=
    DifferentiableWithinAt.comp (g := chartPullback I' ω (f x₀)) (t := range I')
      (extChartAt I x₀ x₀) (by simpa [F_c] using hω')
      (hFc_cd.differentiableWithinAt
        (lt_of_lt_of_le (by norm_num) (le_minSmoothness (𝕜 := 𝕜) (n := 2))).ne')
      (fun _ _ => mem_range_self _)
  have hd2 := (hFc_cd.fderivWithin_right I.uniqueDiffOn le_minSmoothness hx0).differentiableWithinAt
    one_ne_zero
  exact (hω'_comp.continuousAlternatingMapCompContinuousLinearMap hd2).congr_of_eventuallyEq
    heq (heq.self_of_nhdsWithin hx0)

end Differentiability

/-!
## C. The exterior derivative on manifolds
-/

section ExtDeriv

variable (I) in
/-- Exterior derivative of a differential `n`-form on a manifold with values in a normable
Hausdorff space, computed in `extChartAt I x₀` and pulled back to `TangentSpace I x₀`. -/
def mextDeriv {n : ℕ} (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F) (x₀ : M) :
    TangentSpace I x₀ [⋀^Fin (n + 1)]→L[𝕜] F := by
  letI := IsNormableSpace.toNormedSpace 𝕜 F
  letI := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  exact (extDerivWithin (chartPullback I ω x₀) (range I)
    (extChartAt I x₀ x₀)).compContinuousLinearMap
    ((NormedSpace.fromTangentSpace (extChartAt I x₀ x₀)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀))

/-- For normed coefficients, the chart formula can use the given norm. -/
lemma mextDeriv_def {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] G) (x₀ : M) :
    mextDeriv I ω x₀ =
      (extDerivWithin (chartPullback I ω x₀) (range I)
          (extChartAt I x₀ x₀)).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (extChartAt I x₀ x₀)).toContinuousLinearMap.comp
          (mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀)) := by
  ext v
  simp only [mextDeriv, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- At the base point of the chart, `mextDeriv` is the exterior derivative of the chart pullback,
since the chart has identity derivative there. -/
lemma mextDeriv_apply_eq_extDerivWithin {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [IsManifold I 1 M] {n : ℕ} (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] G) (x₀ : M)
    (v : Fin (n + 1) → TangentSpace I x₀) :
    mextDeriv I ω x₀ v =
      extDerivWithin (chartPullback I ω x₀) (range I) (extChartAt I x₀ x₀) v := by
  rw [mextDeriv_def]
  exact congrArg (extDerivWithin (chartPullback I ω x₀) (range I) (extChartAt I x₀ x₀))
    (funext fun i => DFunLike.congr_fun (mfderiv_extChartAt_self (I := I) (x := x₀)) (v i))

/-- On a normed space `E`, `mextDeriv` coincides with Mathlib's `extDeriv`. -/
@[simp] lemma mextDeriv_eq_extDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}
    (ω : E → E [⋀^Fin n]→L[𝕜] G) (x₀ : E) :
    mextDeriv 𝓘(𝕜, E) ω x₀ = extDeriv ω x₀ := by
  have h (w : E) : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) x₀) x₀ w = w := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]; rfl
  refine (mextDeriv_def (I := 𝓘(𝕜, E)) (ω := ω) (x₀ := x₀)).trans ?_
  ext v
  refine (congrArg₂ (fun f w => extDerivWithin f (range 𝓘(𝕜, E)) (extChartAt 𝓘(𝕜, E) x₀ x₀) w)
    (chartPullback_normedSpace ω x₀) (funext fun i => h (v i))).trans ?_
  rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ]; rfl

/-- The exterior derivative of a constant `0`-form vanishes. -/
@[simp] lemma mextDeriv_ofFun_const (c : F) (x₀ : M) :
    mextDeriv I (ofFun I fun _ : M => c) x₀ = 0 := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  ext v
  simp only [mextDeriv, ContinuousAlternatingMap.compContinuousLinearMap_apply, extDerivWithin,
    show chartPullback I (ofFun I fun _ : M => c) x₀ =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty 𝕜 E (Fin 0) c from rfl,
    fderivWithin_fun_const, Pi.zero_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, zero_apply, smul_zero,
    Finset.sum_const_zero]

private lemma extDerivWithin_chartPullback_ofFun {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (g : M → G) (x₀ : M) (v : Fin 1 → E) :
    extDerivWithin (chartPullback I (ofFun I g) x₀) (range I) (extChartAt I x₀ x₀) v =
      fderivWithin 𝕜 (g ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ x₀) (v 0) :=
  DFunLike.congr_fun (extDerivWithin_constOfIsEmpty (g ∘ (extChartAt I x₀).symm)
    (I.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _))) v

/-- For a differentiable map into a normed space `G`, the exterior derivative of the `0`-form
coincides with `mfderiv`. -/
lemma mextDeriv_ofFun_eq_mfderiv [IsManifold I 1 M] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {g : M → G} {x₀ : M} (hg : MDifferentiableAt I 𝓘(𝕜, G) g x₀)
    (v : TangentSpace I x₀) :
    mextDeriv I (ofFun I g) x₀ ![v] =
      NormedSpace.fromTangentSpace (g x₀) (mfderiv I 𝓘(𝕜, G) g x₀ v) :=
  (mextDeriv_apply_eq_extDerivWithin (ofFun I g) x₀ ![v]).trans
    ((extDerivWithin_chartPullback_ofFun (I := I) g x₀ ![v]).trans
      (congrArg (· (v : E)) (hg.hasMFDerivAt.2.fderivWithin
        (I.uniqueDiffOn.uniqueDiffWithinAt
          (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))))))

/-- `mextDeriv` is local: forms agreeing near `x₀` have the same exterior derivative at `x₀`. -/
lemma mextDeriv_eq_of_eventuallyEq {n : ℕ}
    {ω₁ ω₂ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (h : ∀ᶠ x in 𝓝 x₀, ω₁ x = ω₂ x) : mextDeriv I ω₁ x₀ = mextDeriv I ω₂ x₀ := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  dsimp only [mextDeriv]
  congr 1
  exact (chartPullback_eventuallyEq_of_eventuallyEq h).extDerivWithin_eq_of_mem
    (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))

/-- `mextDeriv` is additive on differentiable forms. -/
lemma mextDeriv_add [IsTopologicalAddGroup F] {n : ℕ}
    {ω₁ ω₂ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (h₁ : MDiffFormAt I ω₁ x₀) (h₂ : MDiffFormAt I ω₂ x₀) :
    mextDeriv I (fun x => ω₁ x + ω₂ x) x₀ = mextDeriv I ω₁ x₀ + mextDeriv I ω₂ x₀ := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  have hadd : chartPullback I (fun x => ω₁ x + ω₂ x) x₀ =
      chartPullback I ω₁ x₀ + chartPullback I ω₂ x₀ := by ext y v; rfl
  ext v
  simp only [mextDeriv, hadd, ContinuousAlternatingMap.compContinuousLinearMap_apply, add_apply]
  rw [extDerivWithin_add (I.uniqueDiffOn.uniqueDiffWithinAt
    (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))) h₁ h₂]; rfl

/-- `mextDeriv` commutes with post-composition by a constant continuous linear map. -/
lemma mextDeriv_comp_clm {n : ℕ} (L : F →L[𝕜] F')
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (hω : MDiffFormAt I ω x₀) :
    mextDeriv I (fun x => L.compContinuousAlternatingMap (ω x)) x₀ =
      L.compContinuousAlternatingMap (mextDeriv I ω x₀) := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  let := IsNormableSpace.toNormedSpace 𝕜 F'
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F'
  let compL := ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E F F' (Fin n) L
  have hsx := I.uniqueDiffOn.uniqueDiffWithinAt
    (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))
  have hf := (compL.hasFDerivAt.comp_hasFDerivWithinAt _ hω.hasFDerivWithinAt).fderivWithin hsx
  ext v
  change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin 𝕜 (compL ∘ chartPullback I ω x₀) (range I) (extChartAt I x₀ x₀)) _ =
    L (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin 𝕜 (chartPullback I ω x₀) (range I) (extChartAt I x₀ x₀)) _)
  rw [hf, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul L _ _).symm

private lemma differentiableWithinAt_chartPullback_prod_apply
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {α : ∀ z : M × M', TangentSpace (I.prod I') z →L[𝕜] G} {x₀ : M} {y₀ : M'}
    (hα : DifferentiableWithinAt 𝕜
      (chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀))
      (range (I.prod I')) (extChartAt (I.prod I') (x₀, y₀) (x₀, y₀))) (ξ : E × E') :
    DifferentiableWithinAt 𝕜 (fun q => chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀)
      q ![ξ]) (range I ×ˢ range I') (extChartAt I x₀ x₀, extChartAt I' y₀ y₀) := by
  rw [← ModelWithCorners.range_prod]
  exact (ContinuousAlternatingMap.apply 𝕜 (E × E') G ![ξ]).differentiableAt
    |>.comp_differentiableWithinAt _ hα

/-- If `α (x, y) (0, u)` does not depend on `x`, the chart expression of `α` on `(0, w)` has zero
derivative in base directions. -/
private lemma fderivWithin_chartPullback_prod_vertical
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [IsManifold I 1 M] [IsManifold I' 1 M']
    {α : ∀ z : M × M', TangentSpace (I.prod I') z →L[𝕜] G} {x₀ : M} {y₀ : M'}
    (v : TangentSpace I x₀) (w : TangentSpace I' y₀) {β₂ : ∀ y : M', TangentSpace I' y →L[𝕜] G}
    (hvert : ∀ (x : M) (y : M') (u : TangentSpace I' y), α (x, y) (0, u) = β₂ y u)
    (hα : DifferentiableWithinAt 𝕜
      (chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀))
      (range (I.prod I')) (extChartAt (I.prod I') (x₀, y₀) (x₀, y₀))) :
    fderivWithin 𝕜 (fun q => chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀) q
      ![(0, w)]) (range I ×ˢ range I') (extChartAt I x₀ x₀, extChartAt I' y₀ y₀) (v, 0) = 0 := by
  let p₀ := extChartAt I x₀ x₀; let q₀ := extChartAt I' y₀ y₀
  have hp₀ : p₀ ∈ range I := extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  have hconst : (fun x : E => chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀) (x, q₀)
      ![(0, w)]) =ᶠ[𝓝[range I] p₀] fun _ => β₂ ((extChartAt I' y₀).symm q₀)
        (mfderiv[range I'] (extChartAt I' y₀).symm q₀ w) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with x hx
    refine (chartPullback_ofLinear_prod_apply α x₀ y₀ hx (mem_extChartAt_target y₀) 0 w).trans ?_
    rw [map_zero]; exact hvert _ _ _
  have hcomp := HasFDerivWithinAt.comp p₀
    (differentiableWithinAt_chartPullback_prod_apply hα (0, w)).hasFDerivWithinAt
    ((hasFDerivWithinAt_id p₀ (range I)).prodMk (hasFDerivWithinAt_const q₀ p₀ (range I)))
    (show MapsTo (fun x : E => (x, q₀)) (range I) (range I ×ˢ range I') from
      fun _ ha => ⟨ha, extChartAt_target_subset_range y₀ (mem_extChartAt_target y₀)⟩)
  exact congrArg (· v) ((I.uniqueDiffOn.uniqueDiffWithinAt hp₀).eq hcomp
    ((hasFDerivWithinAt_const (𝕜 := 𝕜) _ p₀ (range I)).congr_of_eventuallyEq hconst
      (hconst.self_of_nhdsWithin hp₀)))

/-- If `α (x₀, y) (v, 0) = g y`, the chart expression of `α` on `(v, 0)` differentiates in fibre
directions as `g`. -/
private lemma fderivWithin_chartPullback_prod_base
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [IsManifold I 1 M] [IsManifold I' 1 M']
    {α : ∀ z : M × M', TangentSpace (I.prod I') z →L[𝕜] G} {x₀ : M} {y₀ : M'}
    (v : TangentSpace I x₀) (w : TangentSpace I' y₀) {g : M' → G}
    (hbase : ∀ y : M', α (x₀, y) (v, 0) = g y)
    (hg : DifferentiableWithinAt 𝕜 (g ∘ (extChartAt I' y₀).symm) (range I') (extChartAt I' y₀ y₀))
    (hα : DifferentiableWithinAt 𝕜
      (chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀))
      (range (I.prod I')) (extChartAt (I.prod I') (x₀, y₀) (x₀, y₀))) :
    fderivWithin 𝕜 (fun q => chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀) q
      ![(v, 0)]) (range I ×ˢ range I') (extChartAt I x₀ x₀, extChartAt I' y₀ y₀) (0, w) =
      fderivWithin 𝕜 (g ∘ (extChartAt I' y₀).symm) (range I') (extChartAt I' y₀ y₀) w := by
  let p₀ := extChartAt I x₀ x₀; let q₀ := extChartAt I' y₀ y₀
  have hq₀ : q₀ ∈ range I' := extChartAt_target_subset_range y₀ (mem_extChartAt_target y₀)
  have hslice : (fun y : E' => chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀) (p₀, y)
      ![(v, 0)]) =ᶠ[𝓝[range I'] q₀] fun y => g ((extChartAt I' y₀).symm y) := by
    have hx : (extChartAt I x₀).symm p₀ = x₀ :=
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
    have hinv_v : mfderiv[range I] (extChartAt I x₀).symm p₀ v =
        tangentSpaceCast I x₀ ((extChartAt I x₀).symm p₀) v :=
      DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := I) (x := x₀)) v
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I') y₀] with y hy
    refine (chartPullback_ofLinear_prod_apply α x₀ y₀ (mem_extChartAt_target x₀) hy v 0).trans ?_
    rw [map_zero, hinv_v]
    exact (congrArg (fun z => α (z, (extChartAt I' y₀).symm y)
      (tangentSpaceCast I x₀ z v, 0)) hx).trans (hbase _)
  have hcomp := HasFDerivWithinAt.comp q₀
    (differentiableWithinAt_chartPullback_prod_apply hα (v, 0)).hasFDerivWithinAt
    ((hasFDerivWithinAt_const p₀ q₀ (range I')).prodMk (hasFDerivWithinAt_id q₀ (range I')))
    (show MapsTo (fun y : E' => (p₀, y)) (range I') (range I ×ˢ range I') from
      fun _ hb => ⟨extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀), hb⟩)
  exact congrArg (· w) ((I'.uniqueDiffOn.uniqueDiffWithinAt hq₀).eq hcomp
    (hg.hasFDerivWithinAt.congr_of_eventuallyEq hslice (hslice.self_of_nhdsWithin hq₀)))

/-- For a differentiable `1`-form `α` on a product manifold `M × M'` whose value on `(0, u)` is
independent of the first factor, evaluating `dα` at `(x₀, y₀)` on `(v, 0)` and `(0, w)` gives
minus the vertical derivative `-d(y ↦ α (x₀, y) (v, 0))_{y₀} w`. -/
lemma mextDeriv_ofLinear_prod_base_vertical [IsManifold I 1 M] [IsManifold I' 1 M']
    {α : ∀ z : M × M', TangentSpace (I.prod I') z →L[𝕜] F}
    {x₀ : M} {y₀ : M'} (v : TangentSpace I x₀) (w : TangentSpace I' y₀)
    {β₂ : ∀ y : M', TangentSpace I' y →L[𝕜] F}
    (hvert : ∀ (x : M) (y : M') (u : TangentSpace I' y), α (x, y) (0, u) = β₂ y u)
    {g : M' → F} (hbase : ∀ y : M', α (x₀, y) (v, 0) = g y)
    (hg : MDiffFormAt I' (ofFun I' g) y₀)
    (hα : MDiffFormAt (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀)) :
    mextDeriv (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀)
        ![((v, 0) : TangentSpace (I.prod I') (x₀, y₀)),
          ((0, w) : TangentSpace (I.prod I') (x₀, y₀))] =
      -mextDeriv I' (ofFun I' g) y₀ ![w] := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  have hβ_diff : DifferentiableWithinAt 𝕜
      (chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀))
      (range I ×ˢ range I') (extChartAt I x₀ x₀, extChartAt I' y₀ y₀) := by
    rw [← ModelWithCorners.range_prod]; exact hα
  have hg' : DifferentiableWithinAt 𝕜 (g ∘ (extChartAt I' y₀).symm) (range I')
      (extChartAt I' y₀ y₀) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE 𝕜 E' F (Fin 0)).toContinuousLinearEquiv
      |>.comp_differentiableWithinAt_iff.1 hg
  have hdg : mextDeriv I' (ofFun I' g) y₀ ![w] =
      fderivWithin 𝕜 (g ∘ (extChartAt I' y₀).symm) (range I') (extChartAt I' y₀ y₀) w :=
    (congrArg (extDerivWithin (chartPullback I' (ofFun I' g) y₀) (range I') (extChartAt I' y₀ y₀))
      (funext fun i => DFunLike.congr_fun (mfderiv_extChartAt_self (I := I') (x := y₀))
        (![w] i))).trans (extDerivWithin_chartPullback_ofFun (I := I') g y₀ ![(w : E')])
  refine (congrArg (extDerivWithin (chartPullback (I.prod I') (ofLinear (I.prod I') α) (x₀, y₀))
      (range (I.prod I')) (extChartAt (I.prod I') (x₀, y₀) (x₀, y₀)))
    (funext fun i => DFunLike.congr_fun
      (mfderiv_extChartAt_self (I := I.prod I') (x := (x₀, y₀))) _)).trans ?_
  rw [hdg, ModelWithCorners.range_prod]
  refine (extDerivWithin_apply hβ_diff ((I.uniqueDiffOn.prod I'.uniqueDiffOn).uniqueDiffWithinAt
    ⟨extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀),
      extChartAt_target_subset_range y₀ (mem_extChartAt_target y₀)⟩) _).trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  exact (congrArg (· - _) (fderivWithin_chartPullback_prod_vertical v w hvert hα)).trans
    ((zero_sub _).trans (congrArg Neg.neg (fderivWithin_chartPullback_prod_base v w hbase hg' hα)))

end ExtDeriv

/-!
## D. Naturality under pullback
-/

section Naturality

/-- The exterior derivative commutes with pullback along any `C^2` map between manifolds. -/
lemma mextDeriv_mpullback {n : ℕ} {r : WithTop ℕ∞}
    [IsManifold I (minSmoothness 𝕜 2) M] [IsManifold I' (minSmoothness 𝕜 2) M']
    {f : M → M'} {ω : ∀ y : M', TangentSpace I' y [⋀^Fin n]→L[𝕜] F} {x₀ : M}
    (hω : MDiffFormAt I' ω (f x₀)) (hf : ContMDiffAt I I' r f x₀)
    (hr : minSmoothness 𝕜 2 ≤ r) :
    mextDeriv I (mpullback I I' f ω) x₀ = mpullback I I' f (mextDeriv I' ω) x₀ := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  let F_c : E → E' := extChartAt I' (f x₀) ∘ f ∘ (extChartAt I x₀).symm
  have hx0 : extChartAt I x₀ x₀ ∈ range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  have hFc_x0 : F_c (extChartAt I x₀ x₀) = extChartAt I' (f x₀) (f x₀) := by
    simp only [F_c, comp_apply, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  have hω' : DifferentiableWithinAt 𝕜 (chartPullback I' ω (f x₀)) (range I')
      (extChartAt I' (f x₀) (f x₀)) := hω
  have hpull : extDerivWithin (chartPullback I (mpullback I I' f ω) x₀)
      (range I) (extChartAt I x₀ x₀) =
      (extDerivWithin (chartPullback I' ω (f x₀)) (range I')
        (extChartAt I' (f x₀) (f x₀))).compContinuousLinearMap
        (fderivWithin 𝕜 F_c (range I) (extChartAt I x₀ x₀)) := by
    rw [(chartPullback_mpullback_eventuallyEq (ω := ω) hf hr).extDerivWithin_eq_of_mem hx0,
      ← hFc_x0]
    exact extDerivWithin_pullback (r := minSmoothness 𝕜 2)
      (by simpa [F_c] using hω') (contMDiffAt_iff.1 (hf.of_le hr)).2 le_rfl
      I.uniqueDiffOn
      (closure_mono (interior_mono (extChartAt_target_subset_range x₀))
        (extChartAt_target_subset_closure_interior (mem_extChartAt_target x₀)))
      hx0 (fun _ _ => mem_range_self _)
  have hfd := hf.mdifferentiableAt
    (lt_of_lt_of_le (by norm_num) ((le_minSmoothness (𝕜 := 𝕜) (n := 2)).trans hr)).ne'
  have hF_deriv := hfd.hasMFDerivAt.2.fderivWithin (I.uniqueDiffOn.uniqueDiffWithinAt hx0)
  ext v
  dsimp only [mextDeriv, mpullback_apply]
  rw [hpull, mfderiv_extChartAt_self, mfderiv_extChartAt_self]
  exact congrArg _ (funext fun i => DFunLike.congr_fun hF_deriv (v i))

end Naturality

/-!
## E. Cartan's vector-field formula for one-forms
-/

section VectorFieldFormula

private lemma mfderiv_extChartAt_symm_inverse [IsManifold I 1 M] (x₀ : M) :
    (mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ x₀)).inverse =
      mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀ :=
  ContinuousLinearMap.inverse_eq
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (mem_extChartAt_source x₀))
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (mem_extChartAt_source x₀))

private lemma mfderiv_extChartAt_inverse [IsManifold I 1 M] (x₀ : M) :
    (mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀).inverse =
      mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ x₀) :=
  ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (mem_extChartAt_source x₀))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (mem_extChartAt_source x₀))

private lemma mpullbackWithin_extChartAt_symm_self [IsManifold I 1 M]
    (V : ∀ x : M, TangentSpace I x) (x₀ : M) :
    (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I)
        (extChartAt I x₀ x₀) : E) =
      NormedSpace.fromTangentSpace (extChartAt I x₀ x₀)
        (mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀ (V x₀)) := by
  have hx : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
  exact (DFunLike.congr_fun (mfderiv_extChartAt_symm_inverse (I := I) x₀) _).trans
    (congrArg (fun z => mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀ (V z)) hx)

omit [IsNormableSpace 𝕜 F] [T2Space F] in
private lemma chartEval_vectorField_eventuallyEq [IsManifold I 1 M]
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[𝕜] F)
    (U : ∀ x : M, TangentSpace I x) (x₀ : M) :
    let U_c : E → E :=
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm U (range I)
    (fun y => chartPullback I ω x₀ y ![U_c y]) =ᶠ[𝓝[range I] (extChartAt I x₀ x₀)]
      (fun x => ω x ![U x]) ∘ (extChartAt I x₀).symm := by
  intro U_c
  filter_upwards [extChartAt_target_mem_nhdsWithin x₀] with y hy
  simp only [chartPullback_apply, U_c, VectorField.mpullbackWithin_apply, comp_apply]
  congr 1
  funext i
  fin_cases i
  exact (isInvertible_mfderivWithin_extChartAt_symm hy).self_apply_inverse _

private lemma differentiableWithinAt_chartVectorField [IsManifold I 2 M]
    {U : ∀ x : M, TangentSpace I x} {x₀ : M} (hU : MDiffAt (T% U) x₀) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm U (range I) : E → E)
      (range I) (extChartAt I x₀ x₀) := by
  let e := extChartAt I x₀
  have hT : ContMDiffAt I.tangent 𝓘(𝕜, E).tangent 1 (tangentMap I 𝓘(𝕜, E) e)
      (U x₀ : TangentBundle I M) :=
    (contMDiffAt_extChartAt (I := I) (n := 2) (x := x₀)).contMDiffAt_tangentMap
      (X := (U x₀ : TangentBundle I M)) le_rfl
  have h : MDifferentiableAt I 𝓘(𝕜, E)
      (fun z => (mfderiv I 𝓘(𝕜, E) e z (U z) : E)) (e.symm (e x₀)) := by
    rw [e.left_inv (mem_extChartAt_source x₀)]
    have hpush := (hT.mdifferentiableAt one_ne_zero).comp (f := T% U) x₀ hU
    exact ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(𝕜, E) (n := 1)).mdifferentiable
      one_ne_zero _).comp (f := tangentMap I 𝓘(𝕜, E) e ∘ (T% U)) x₀ hpush
  have h' := (h.comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm (I := I) (mem_extChartAt_target x₀)))
      |>.differentiableWithinAt
  have heq : (VectorField.mpullbackWithin 𝓘(𝕜, E) I e.symm U (range I) : E → E)
      =ᶠ[nhdsWithin (e x₀) (range I)] (fun z => (mfderiv I 𝓘(𝕜, E) e z (U z) : E)) ∘ e.symm := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    exact DFunLike.congr_fun (ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hy)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy)) (U (e.symm y))
  exact h'.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)))

omit [IsNormableSpace 𝕜 F] [T2Space F] in
/-- The chart expression of the Lie bracket of two vector fields at `x₀` evaluates a one-form to its
value on the manifold Lie bracket. -/
private lemma chartPullback_lieBracketWithin [IsManifold I 2 M]
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[𝕜] F) {x₀ : M}
    (V W : ∀ x : M, TangentSpace I x) :
    chartPullback I ω x₀ (extChartAt I x₀ x₀)
      ![VectorField.lieBracketWithin 𝕜
        (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I))
        (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm W (range I))
        (range I) (extChartAt I x₀ x₀)] =
      ω x₀ ![VectorField.mlieBracket I V W x₀] := by
  have hx : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
  simp only [chartPullback_apply]
  have hbr_eq : mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ x₀)
      ((NormedSpace.fromTangentSpace (extChartAt I x₀ x₀)).symm
        (VectorField.lieBracketWithin 𝕜
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I))
          (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm W (range I))
          (range I) (extChartAt I x₀ x₀))) =
      tangentSpaceCast I x₀ ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (VectorField.mlieBracket I V W x₀) := by
    simp only [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply,
      preimage_univ, univ_inter, mfderiv_extChartAt_inverse]
    rfl
  exact (congrArg (ω _) (funext fun i => by fin_cases i; exact hbr_eq)).trans
    (congrArg (fun z => ω z ![VectorField.mlieBracket I V W x₀]) hx)

/-- Cartan's vector-field formula `dω(V, W) = d(ω W)(V) − d(ω V)(W) − ω([V, W])` for one-forms on
a manifold with values in any normable Hausdorff space. -/
lemma mextDeriv_apply_vectorField_one [IsManifold I 2 M]
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[𝕜] F}
    {V W : ∀ x : M, TangentSpace I x} {x₀ : M}
    (hω : MDiffFormAt I ω x₀) (hV : MDiffAt (T% V) x₀) (hW : MDiffAt (T% W) x₀) :
    mextDeriv I ω x₀ ![V x₀, W x₀] =
      mextDeriv I (ofFun I fun x => ω x ![W x]) x₀ ![V x₀] -
        mextDeriv I (ofFun I fun x => ω x ![V x]) x₀ ![W x₀] -
        ω x₀ ![VectorField.mlieBracket I V W x₀] := by
  let := IsNormableSpace.toNormedSpace 𝕜 F
  let := IsNormableSpace.toNormedAddCommGroup 𝕜 F
  let V_c : E → E := VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm V (range I)
  let W_c : E → E := VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm W (range I)
  have hx0 : extChartAt I x₀ x₀ ∈ range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)
  have hV0 : V_c (extChartAt I x₀ x₀) = _ := mpullbackWithin_extChartAt_symm_self V x₀
  have hW0 : W_c (extChartAt I x₀ x₀) = _ := mpullbackWithin_extChartAt_symm_self W x₀
  have hvec : (fun i : Fin 2 => NormedSpace.fromTangentSpace (extChartAt I x₀ x₀)
      (mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x₀ (![V x₀, W x₀] i))) =
      fun i : Fin 2 => (![V_c, W_c] i) (extChartAt I x₀ x₀) := by
    funext i; fin_cases i; exacts [hV0.symm, hW0.symm]
  have hvf := extDerivWithin_apply_vectorField (n := 0) (ω := chartPullback I ω x₀)
    (V := ![V_c, W_c]) hω (fun i => by
      fin_cases i; exacts [differentiableWithinAt_chartVectorField hV,
        differentiableWithinAt_chartVectorField hW])
    (I.uniqueDiffOn.uniqueDiffWithinAt hx0)
  dsimp only [mextDeriv]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hvec, hvf, Fin.sum_univ_two, Fin.sum_univ_one,
    show Finset.Ici (0 : Fin 1) = {0} by decide, Finset.sum_singleton]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul, add_zero,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_eq, ← sub_eq_add_neg]
  rw [show (fun y => chartPullback I ω x₀ y ((0 : Fin 2).removeNth (![V_c, W_c] · y))) =
      fun y => chartPullback I ω x₀ y ![W_c y] by funext y; congr 1; funext i; fin_cases i; rfl,
    show (fun y => chartPullback I ω x₀ y ((1 : Fin 2).removeNth (![V_c, W_c] · y))) =
      fun y => chartPullback I ω x₀ y ![V_c y] by funext y; congr 1; funext i; fin_cases i; rfl,
    hV0, hW0, chartPullback_lieBracketWithin ω V W,
    (chartEval_vectorField_eventuallyEq ω W x₀).fderivWithin_eq
      ((chartEval_vectorField_eventuallyEq ω W x₀).self_of_nhdsWithin hx0),
    (chartEval_vectorField_eventuallyEq ω V x₀).fderivWithin_eq
      ((chartEval_vectorField_eventuallyEq ω V x₀).self_of_nhdsWithin hx0),
    extDerivWithin_chartPullback_ofFun (fun x => ω x ![W x]) x₀,
    extDerivWithin_chartPullback_ofFun (fun x => ω x ![V x]) x₀]

/-- Cartan's vector-field formula for a one-form given as a family of continuous linear maps
`α : ∀ x, TangentSpace I x →L[𝕜] F`. -/
lemma mextDeriv_ofLinear_apply_vectorField [IsManifold I 2 M]
    {α : ∀ x : M, TangentSpace I x →L[𝕜] F}
    {V W : ∀ x : M, TangentSpace I x} {x₀ : M}
    (hα : MDiffFormAt I (ofLinear I α) x₀)
    (hV : MDiffAt (T% V) x₀) (hW : MDiffAt (T% W) x₀) :
    mextDeriv I (ofLinear I α) x₀ ![V x₀, W x₀] =
      mextDeriv I (ofFun I fun x => α x (W x)) x₀ ![V x₀] -
      mextDeriv I (ofFun I fun x => α x (V x)) x₀ ![W x₀] -
      α x₀ (VectorField.mlieBracket I V W x₀) :=
  mextDeriv_apply_vectorField_one hα hV hW

/-- Cartan's formula when `α` takes constant values on `V` and `W`:
`dα(V, W) = -α([V, W])`. -/
lemma mextDeriv_ofLinear_apply_vectorField_of_const [IsManifold I 2 M]
    {α : ∀ x : M, TangentSpace I x →L[𝕜] F}
    {V W : ∀ x : M, TangentSpace I x} {x₀ : M}
    (hα : MDiffFormAt I (ofLinear I α) x₀)
    (hV : MDiffAt (T% V) x₀) (hW : MDiffAt (T% W) x₀) {a b : F}
    (hαV : ∀ x, α x (V x) = a) (hαW : ∀ x, α x (W x) = b) :
    mextDeriv I (ofLinear I α) x₀ ![V x₀, W x₀] = -α x₀ (VectorField.mlieBracket I V W x₀) := by
  rw [mextDeriv_ofLinear_apply_vectorField hα hV hW, funext hαV, funext hαW,
    mextDeriv_ofFun_const, mextDeriv_ofFun_const]
  simp

end VectorFieldFormula

end DifferentialForm
