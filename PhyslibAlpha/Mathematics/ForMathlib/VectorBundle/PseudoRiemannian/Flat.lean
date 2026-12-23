/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Lemmas
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.PseudoRiemannian
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Lowering an index in a pseudo-Riemannian bundle

In a `C^n` pseudo-Riemannian bundle, a fibre vector is determined by its pairings with sections,
and lowering an index, `v ↦ pseudoInner ℝ v ·`, is a `C^n` section of `Hom(E, E⋆)`: it sends
`C^n` sections to `C^n` covector fields.

## i. Overview

These are the inputs to the Koszul formula.

## ii. Key results

* `Bundle.injective_inner_mdifferentiableAt_section`: nondegeneracy in the form the Levi-Civita
  construction uses, a fibre vector is determined by its pairings with differentiable sections.
* `Bundle.contMDiff_pseudoInnerSL`: lowering an index is a `C^n` section of `Hom(E, E⋆)`.
* `ContMDiffWithinAt.pseudoInnerSL_bundle`, `MDifferentiableWithinAt.pseudoInnerSL_bundle`: index
  lowering sends `C^n` (differentiable) sections to `C^n` (differentiable) covector fields.

## iii. Table of contents

- A. Nondegeneracy: a fibre vector is determined by its pairings
- B. Smoothness of index lowering

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable`
-/

@[expose] public section

open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Bundle Topology ContDiff

namespace Bundle

/-!
## A. Nondegeneracy: a fibre vector is determined by its pairings
-/

section Injective

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E]

variable (IB F E) in
/-- A vector in `E x` is determined by its pairings with the sections that are differentiable
at `x`.

This is nondegeneracy of the fibrewise form, transported along `FiberBundle.extend`: no positivity
and no finiteness of rank is involved, so this is the form in which the Levi-Civita construction
actually needs it. -/
lemma injective_inner_mdifferentiableAt_section (x : B) :
    Function.Injective (fun X₀ : E x ↦
      fun (Z : Π x, E x) (_ : MDiffAt (T% Z) x) ↦ pseudoInner ℝ X₀ (Z x)) := by
  intro X₀ Y₀ h
  refine sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hw := congr($h _ (FiberBundle.mdifferentiableAt_extend (V := E) _ _ w))
  simp only [FiberBundle.extend_apply_self] at hw
  rw [← PseudoInnerProductSpace.pseudoInnerSL_apply, map_sub, sub_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply, hw,
      sub_self]

variable (IB F E) in
/-- A vector in `E x` is determined by its pairings with the sections that are `C^n` at `x`. -/
lemma injective_inner_contMDiffAt_section (n : ℕ∞ω) (x : B) :
    Function.Injective (fun X₀ : E x ↦
      fun (Z : Π x, E x) (_ : CMDiffAt n (T% Z) x) ↦ pseudoInner ℝ X₀ (Z x)) := by
  intro X₀ Y₀ h
  refine sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hw := congr($h _ (FiberBundle.contMDiffAt_extend (V := E) _ _ w))
  simp only [FiberBundle.extend_apply_self] at hw
  rw [← PseudoInnerProductSpace.pseudoInnerSL_apply, map_sub, sub_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply, hw,
      sub_self]

end Injective

/-!
## B. Smoothness of index lowering
-/

section Flat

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
  [h : IsContMDiffPseudoRiemannianBundle IB n F E]
  {b : M → B} {v : ∀ x, E (b x)} {s : Set M} {x : M}

variable (IB n F E) in
/-- Index lowering is a smooth section of `Hom(E, E⋆)`. -/
lemma contMDiff_pseudoInnerSL :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : B ↦ E z →L[ℝ] E z →L[ℝ] ℝ) y
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := E y))) := by
  obtain ⟨g, g_smooth, hg⟩ := h.exists_contMDiff
  have hEq : ∀ y : B, PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E y)) = g y :=
    fun y ↦ by
    ext w w'; rw [PseudoInnerProductSpace.pseudoInnerSL_apply]; exact hg y w w'
  simpa only [hEq] using g_smooth

/-- Index lowering sends smooth sections to smooth covector fields. -/
lemma _root_.ContMDiffWithinAt.pseudoInnerSL_bundle
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) s x := by
  have hb : ContMDiffWithinAt IM IB n b s x := by
    simp only [contMDiffWithinAt_totalSpace_iff] at hv
    exact hv.1
  exact ContMDiffWithinAt.clm_bundle_apply (F₁ := F) (F₂ := F →L[ℝ] ℝ)
    (ContMDiffAt.comp_contMDiffWithinAt x (contMDiff_pseudoInnerSL IB n F E).contMDiffAt hb) hv

/-- Index lowering sends smooth sections to smooth covector fields. -/
lemma _root_.ContMDiffAt.pseudoInnerSL_bundle
    (hv : ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) x) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) x :=
  ContMDiffWithinAt.pseudoInnerSL_bundle hv

/-- Index lowering sends smooth sections to smooth covector fields. -/
lemma _root_.ContMDiffOn.pseudoInnerSL_bundle
    (hv : ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) s) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) s :=
  fun x hx ↦ (hv x hx).pseudoInnerSL_bundle

/-- Index lowering sends smooth sections to smooth covector fields. -/
lemma _root_.ContMDiff.pseudoInnerSL_bundle
    (hv : ContMDiff IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) :=
  fun x ↦ (hv x).pseudoInnerSL_bundle

end Flat

section MDifferentiableFlat

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsContMDiffPseudoRiemannianBundle IB 1 F E]
  {b : M → B} {v : ∀ x, E (b x)} {s : Set M} {x : M}

/-- Index lowering sends differentiable sections to differentiable covector fields. -/
lemma _root_.MDifferentiableWithinAt.pseudoInnerSL_bundle
    (hv : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) s x) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) s x := by
  have hb : MDifferentiableWithinAt IM IB b s x := by
    simp only [mdifferentiableWithinAt_totalSpace] at hv
    exact hv.1
  exact MDifferentiableWithinAt.clm_bundle_apply (F₁ := F) (F₂ := F →L[ℝ] ℝ)
    (MDifferentiableAt.comp_mdifferentiableWithinAt x
      ((contMDiff_pseudoInnerSL IB 1 F E).mdifferentiableAt one_ne_zero) hb) hv

/-- Index lowering sends differentiable sections to differentiable covector fields. -/
lemma _root_.MDifferentiableAt.pseudoInnerSL_bundle
    (hv : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) x) :
    MDifferentiableAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) x :=
  MDifferentiableWithinAt.pseudoInnerSL_bundle hv

/-- Index lowering sends differentiable sections to differentiable covector fields. -/
lemma _root_.MDifferentiableOn.pseudoInnerSL_bundle
    (hv : MDifferentiableOn IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) s) :
    MDifferentiableOn IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) s :=
  fun x hx ↦ (hv x hx).pseudoInnerSL_bundle

/-- Index lowering sends differentiable sections to differentiable covector fields. -/
lemma _root_.MDifferentiable.pseudoInnerSL_bundle
    (hv : MDifferentiable IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E))) :
    MDifferentiable IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m)
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E (b m))) (v m))) :=
  fun x ↦ (hv x).pseudoInnerSL_bundle

end MDifferentiableFlat

end Bundle
