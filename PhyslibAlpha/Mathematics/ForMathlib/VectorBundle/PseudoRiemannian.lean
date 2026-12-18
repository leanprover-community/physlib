/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.LocallyConstant.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Signature

/-!
# Pseudo-Riemannian vector bundles

A vector bundle is pseudo-Riemannian when a pseudo-inner product on its fibres depends smoothly
on the base point.

## i. Overview

Given a real vector bundle whose fibres carry a `PseudoInnerProductSpace ℝ`, the class
`IsContMDiffPseudoRiemannianBundle IB n F E` says that the form is a `C^n` section of the bundle
of bilinear forms. It is the indefinite analogue of Mathlib's `IsContMDiffRiemannianBundle`,
which implies it, so everything below applies to Riemannian bundles. The pairing of two `C^n`
sections is `C^n`, a bundled `Bundle.ContMDiffPseudoRiemannianMetric` defines the fibrewise forms
together with their smoothness, and the index of the fibres is locally constant on the base.

The following code block is the standard way to say "Let `E` be a smooth vector bundle equipped
with a `C^n` pseudo-Riemannian structure over a `C^n` manifold `B`":
```
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : WithTop ℕ∞}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  [IsManifold IB n B] [ContMDiffVectorBundle n F E IB]
  [IsContMDiffPseudoRiemannianBundle IB n F E]
```

O'Neill's metric tensors are smooth and have constant index by definition. Here the form is
`C^n` for any `n`, the base may have corners and need not be Hausdorff, the fibres may be
infinite-dimensional, and the local constancy of the index is a theorem which uses only the
continuity of the form. Unlike `Bundle.ContMDiffRiemannianMetric`, the bundled metric has no
boundedness field: that field serves to build a norm on the fibres, and an indefinite form
defines none.

## ii. Key results

- `IsContMDiffPseudoRiemannianBundle IB n F E` : the fibrewise pseudo-inner product is `C^n`.
- `IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle` : a Riemannian bundle is a
  pseudo-Riemannian bundle.
- `ContMDiff.pseudoInner_bundle` : the pairing of two `C^n` sections is `C^n`, with its variants
  within a set, at a point, and for differentiability.
- `Bundle.ContMDiffPseudoRiemannianMetric` : a bundled `C^n` pseudo-Riemannian metric, and the
  fibrewise forms `toPseudoInnerProductSpace` it defines; their pairing is the metric's field
  (`pseudoInner_toPseudoInnerProductSpace`), and two metrics with the same forms are equal.
- `Bundle.isLocallyConstant_index_of_continuous` : the index of a continuous fibrewise form is
  locally constant, and `Bundle.isLocallyConstant_index` is the `C^n` case.

## iii. Table of contents

- A. Smooth pseudo-Riemannian bundles
- B. Riemannian and trivial bundles
- C. Smoothness of the pairing
- D. Bundled pseudo-Riemannian metrics
- E. Local constancy of the index

## iv. References

- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3, Definition 1.
- Mathlib's Riemannian bundles, in `Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean`.

-/

@[expose] public section

open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Topology ContDiff

/-!

## A. Smooth pseudo-Riemannian bundles

-/

section

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- A real vector bundle whose fibres carry a pseudo-inner product is *`C^n` pseudo-Riemannian*
if the form depends `C^n` on the base point. As for `IsContMDiffRiemannianBundle`, this is the
existence of a `C^n` section of the bundle of bilinear forms which agrees with the fibrewise
form. -/
class IsContMDiffPseudoRiemannianBundle : Prop where
  exists_contMDiff : ∃ g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ,
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b))
    ∧ ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w

lemma IsContMDiffPseudoRiemannianBundle.of_le
    [h : IsContMDiffPseudoRiemannianBundle IB n F E] (h' : n' ≤ n) :
    IsContMDiffPseudoRiemannianBundle IB n' F E := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  exact ⟨g, hg.of_le h', hgE⟩

instance {a : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle IB ∞ F E] [h : LEInfty a] :
    IsContMDiffPseudoRiemannianBundle IB a F E :=
  IsContMDiffPseudoRiemannianBundle.of_le h.out

instance {a : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle IB ω F E] :
    IsContMDiffPseudoRiemannianBundle IB a F E :=
  IsContMDiffPseudoRiemannianBundle.of_le le_top

instance [IsContMDiffPseudoRiemannianBundle IB 1 F E] :
    IsContMDiffPseudoRiemannianBundle IB 0 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le zero_le_one

instance [IsContMDiffPseudoRiemannianBundle IB 2 F E] :
    IsContMDiffPseudoRiemannianBundle IB 1 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le one_le_two

instance [IsContMDiffPseudoRiemannianBundle IB 3 F E] :
    IsContMDiffPseudoRiemannianBundle IB 2 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le (n := 3) (by norm_cast)

end

/-!

## B. Riemannian and trivial bundles

-/

section

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

/-- A `C^n` Riemannian bundle is a `C^n` pseudo-Riemannian bundle for its inner product. -/
instance IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    [h : IsContMDiffRiemannianBundle IB n F E] :
    IsContMDiffPseudoRiemannianBundle IB n F E := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  exact ⟨g, hg, hgE⟩

/-- A trivial bundle whose model fibre is a pseudo-inner product space is pseudo-Riemannian. -/
instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoInnerProductSpace ℝ F] :
    IsContMDiffPseudoRiemannianBundle IB n F (Bundle.Trivial B F) := by
  refine ⟨fun _ ↦ PseudoInnerProductSpace.pseudoInnerSL, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp only [contMDiffAt_section_iff]
  convert! contMDiffAt_const (c := (PseudoInnerProductSpace.pseudoInnerSL :
    F →L[ℝ] F →L[ℝ] ℝ))
  ext v w
  simp [hom_trivializationAt_apply, inCoordinates]

end

/-!

## C. Smoothness of the pairing

-/

section Pairing

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}

section ContMDiff

variable [h : IsContMDiffPseudoRiemannianBundle IB n F E]

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiffWithinAt.pseudoInner_bundle
    (hv : CMDiffAt[s] n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt[s] n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt[s] n (fun m ↦ pseudoInner ℝ (v m) (w m)) x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  simp only [hgE]
  have hb : CMDiffAt[s] n b x := (contMDiffWithinAt_totalSpace_iff.mp hv).1
  have hgvw : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ)) n
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (ContMDiffAt.comp_contMDiffWithinAt x hg.contMDiffAt hb) hv hw
  exact (contMDiffWithinAt_totalSpace_iff.mp hgvw).2

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiffAt.pseudoInner_bundle
    (hv : CMDiffAt n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt n (fun m ↦ pseudoInner ℝ (v m) (w m)) x :=
  ContMDiffWithinAt.pseudoInner_bundle hv hw

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiffOn.pseudoInner_bundle
    (hv : CMDiff[s] n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff[s] n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff[s] n (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x hx ↦ (hv x hx).pseudoInner_bundle (hw x hx)

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiff.pseudoInner_bundle
    (hv : CMDiff n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff n (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x ↦ (hv x).pseudoInner_bundle (hw x)

end ContMDiff

section MDifferentiable

variable [h : IsContMDiffPseudoRiemannianBundle IB 1 F E]

/-- The pairing of two differentiable maps into the same fibres of a `C^1` pseudo-Riemannian
bundle is differentiable. -/
lemma MDifferentiableWithinAt.pseudoInner_bundle
    (hv : MDiffAt[s] (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt[s] (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt[s] (fun m ↦ pseudoInner ℝ (v m) (w m)) x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  simp only [hgE]
  have hb : MDiffAt[s] b x := ((mdifferentiableWithinAt_totalSpace ..).mp hv).1
  have hgvw : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ))
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    MDifferentiableWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (MDifferentiableAt.comp_mdifferentiableWithinAt x
        (hg.mdifferentiableAt one_ne_zero) hb) hv hw
  exact ((mdifferentiableWithinAt_totalSpace ..).mp hgvw).2

/-- The pairing of two differentiable maps into the same fibres of a `C^1` pseudo-Riemannian
bundle is differentiable. -/
lemma MDifferentiableAt.pseudoInner_bundle
    (hv : MDiffAt (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt (fun m ↦ pseudoInner ℝ (v m) (w m)) x :=
  MDifferentiableWithinAt.pseudoInner_bundle hv hw

/-- The pairing of two differentiable maps into the same fibres of a `C^1` pseudo-Riemannian
bundle is differentiable. -/
lemma MDifferentiableOn.pseudoInner_bundle
    (hv : MDiff[s] (fun m ↦ (v m : TotalSpace F E)))
    (hw : MDiff[s] (fun m ↦ (w m : TotalSpace F E))) :
    MDiff[s] (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x hx ↦ (hv x hx).pseudoInner_bundle (hw x hx)

/-- The pairing of two differentiable maps into the same fibres of a `C^1` pseudo-Riemannian
bundle is differentiable. -/
lemma MDifferentiable.pseudoInner_bundle
    (hv : MDiff (fun m ↦ (v m : TotalSpace F E)))
    (hw : MDiff (fun m ↦ (w m : TotalSpace F E))) :
    MDiff (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x ↦ (hv x).pseudoInner_bundle (hw x)

end MDifferentiable

end Pairing

namespace Bundle

/-!

## D. Bundled pseudo-Riemannian metrics

-/

section Construction

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- A `C^n` pseudo-Riemannian metric on a vector bundle: a `C^n` family of symmetric nondegenerate
bilinear forms on the fibres. It defines the fibrewise pseudo-inner products through
`toPseudoInnerProductSpace`. -/
structure ContMDiffPseudoRiemannianMetric where
  /-- The bilinear form on the fibre over `b`. -/
  protected pseudoInner (b : B) : E b →L[ℝ] E b →L[ℝ] ℝ
  protected symm (b : B) (v w : E b) : pseudoInner b v w = pseudoInner b w v
  nondegenerate (b : B) (v : E b) (hv : ∀ w : E b, pseudoInner b v w = 0) : v = 0
  contMDiff : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (pseudoInner b))

namespace ContMDiffPseudoRiemannianMetric

/-- The pseudo-inner product which a pseudo-Riemannian metric defines on the fibre over `b`. -/
abbrev toPseudoInnerProductSpace (g : ContMDiffPseudoRiemannianMetric IB n F E) (b : B) :
    PseudoInnerProductSpace ℝ (E b) where
  pseudoInnerSL := g.pseudoInner b
  pseudoInner_conj_symm v w := by simpa using g.symm b w v
  pseudoInner_nondegenerate := g.nondegenerate b

/-- The pseudo-inner product that a metric defines on a fibre is its bilinear form there. -/
@[simp]
lemma pseudoInner_toPseudoInnerProductSpace (g : ContMDiffPseudoRiemannianMetric IB n F E)
    (b : B) (v w : E b) :
    (letI := g.toPseudoInnerProductSpace b; pseudoInner ℝ v w) = g.pseudoInner b v w :=
  rfl

/-- Two metrics with the same bilinear forms are equal. -/
@[ext]
lemma ext {g g' : ContMDiffPseudoRiemannianMetric IB n F E}
    (h : ∀ b, g.pseudoInner b = g'.pseudoInner b) : g = g' := by
  obtain ⟨_, _, _, _⟩ := g
  obtain ⟨_, _, _, _⟩ := g'
  congr
  exact funext h

instance (g : ContMDiffPseudoRiemannianMetric IB n F E) :
    letI : ∀ b, PseudoInnerProductSpace ℝ (E b) := g.toPseudoInnerProductSpace
    IsContMDiffPseudoRiemannianBundle IB n F E :=
  letI : ∀ b, PseudoInnerProductSpace ℝ (E b) := g.toPseudoInnerProductSpace
  ⟨g.pseudoInner, g.contMDiff, fun _ _ _ ↦ rfl⟩

end ContMDiffPseudoRiemannianMetric

end Construction

/-!

## E. Local constancy of the index

-/

section Index

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

omit [∀ x, PseudoInnerProductSpace ℝ (E x)] in
/-- In the trivialization at `x₀` of the bundle of bilinear forms, a form on the fibre over `x`
reads as its transport along the trivialization of `E`. -/
lemma trivializationAt_bilinearForm_apply {x₀ x : B}
    (hx : x ∈ (trivializationAt F E x₀).baseSet) (φ : E x →L[ℝ] E x →L[ℝ] ℝ) (u u' : F) :
    (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x₀ ⟨x, φ⟩).2 u u' =
      φ ((trivializationAt F E x₀).symm x u) ((trivializationAt F E x₀).symm x u') := by
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Bundle.Trivial B ℝ)
    hx hx (by simp)]
  simp

/-- In the trivialization at `x₀`, the quadratic form of the fibre over `x` is equivalent to the
quadratic form it reads as on the model fibre. -/
lemma equivalent_toQuadraticForm_trivializationAt {x₀ x : B}
    (hx : x ∈ (trivializationAt F E x₀).baseSet) {φ : E x →L[ℝ] E x →L[ℝ] ℝ}
    (hφ : ∀ v w : E x, pseudoInner ℝ v w = φ v w) :
    (PseudoInnerProductSpace.toQuadraticForm (E x)).Equivalent
      (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x₀
        ⟨x, φ⟩).2.toBilinForm.toQuadraticMap :=
  ⟨⟨((trivializationAt F E x₀).continuousLinearEquivAt ℝ x hx).toLinearEquiv, fun v ↦ by
    simp [trivializationAt_bilinearForm_apply hx, hφ,
      (trivializationAt F E x₀).symm_apply_apply_mk hx]⟩⟩

/-- If the model fibre is infinite-dimensional, every fibre has index `0`. -/
lemma index_eq_zero_of_not_finiteDimensional (hF : ¬FiniteDimensional ℝ F) (x : B) :
    PseudoInnerProductSpace.index (E x) = 0 :=
  Nat.eq_zero_of_le_zero <| (PseudoInnerProductSpace.index_le_finrank (E x)).trans_eq <| by
    rw [((trivializationAt F E x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq,
      finrank_of_not_finite hF]

/-- **The index is locally constant**, for a merely continuous fibrewise form: Sylvester's law of
inertia, transported to the model fibre by local trivializations. In infinite dimension the
index is `0` everywhere. -/
lemma isLocallyConstant_index_of_continuous (g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ)
    (hg : Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x (g x))
    (hgE : ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w) :
    IsLocallyConstant fun x ↦ PseudoInnerProductSpace.index (E x) := by
  by_cases hF : FiniteDimensional ℝ F
  · refine IsLocallyConstant.iff_eventually_eq _ |>.mpr fun x₀ ↦ ?_
    have hx₀ := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) x₀
    obtain ⟨e₀⟩ := equivalent_toQuadraticForm_trivializationAt hx₀ (hgE x₀)
    have hrad := e₀.map_radical
    rw [PseudoInnerProductSpace.radical_toQuadraticForm_eq_bot, Submodule.map_bot] at hrad
    filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds hx₀,
      ((FiberBundle.continuousAt_section _ x₀).mp hg.continuousAt).eventually
        (ContinuousLinearMap.eventually_sigNeg_eq hrad.symm)] with x hx hsig
    rw [PseudoInnerProductSpace.index, (equivalent_toQuadraticForm_trivializationAt hx
      (hgE x)).sigNeg_eq, hsig.2.2, ← (equivalent_toQuadraticForm_trivializationAt hx₀
      (hgE x₀)).sigNeg_eq, ← PseudoInnerProductSpace.index]
  · exact .of_constant _ fun x y ↦ by
      rw [index_eq_zero_of_not_finiteDimensional hF x, index_eq_zero_of_not_finiteDimensional hF y]

end Index

section IndexSmooth

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- The index of a `C^n` pseudo-Riemannian bundle is locally constant. -/
lemma isLocallyConstant_index [h : IsContMDiffPseudoRiemannianBundle IB n F E] :
    IsLocallyConstant fun x ↦ PseudoInnerProductSpace.index (E x) := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  exact isLocallyConstant_index_of_continuous g hg.continuous hgE

end IndexSmooth

end Bundle
