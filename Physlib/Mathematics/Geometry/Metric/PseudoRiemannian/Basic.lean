/-
Copyright (c) 2026 Matteo Cipollina and Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Physlib.Mathematics.InnerProductSpace.PseudoInner
meta import Lean.Util.CollectAxioms

/-!
# Regularity of a pseudo-Riemannian bundle metric

Fibrewise pseudo-inner products form a metric of class `C^n` when they define a `C^n` section.

## i. Overview

The section takes values in the bundle of continuous bilinear forms. On an open subset of a
normed space its manifold regularity can be checked on the coordinate coefficients.

## ii. Key results

- `IsContMDiffPseudoRiemannianBundle` states regularity on any vector bundle.
- `TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff` gives the open-chart criterion.

## iii. Table of contents

- A. Regularity of the fibre metric
- B. Bilinear forms on an open coordinate domain

## iv. References

See Mathlib's construction of the bundle of continuous linear maps.
-/

@[expose] public section

open Bundle ContinuousLinearMap TopologicalSpace
open scoped Manifold ContDiff Bundle

/-!
## A. Regularity of the fibre metric
-/

section


variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- The fibrewise pseudo-inner product depends `C^n`-smoothly on the base point.

As in `IsContMDiffRiemannianBundle`, this is phrased as the existence of a smooth family agreeing
with the fibrewise structure, keeping the class `Prop`-valued. -/
class IsContMDiffPseudoRiemannianBundle : Prop where
  exists_contMDiff : ∃ g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ,
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b))
    ∧ ∀ (x : B) (v w : E x), pseudoInner v w = g x v w

end

/-!
## B. Bilinear forms on an open coordinate domain
-/

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens V}

/-- Regularity of a section of bilinear forms on an open subset of its model space is
equivalent to regularity of its coordinate representation at the point. -/
lemma contMDiffAt_bilinearForm_iff {n : ℕ∞ω} {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : U} :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) n
      (fun x : U ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x : U ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ)
        x (g x)) x₀ ↔ ContDiffAt ℝ n g x₀ := by
  have hinv (x : U) (v : V) : (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symm x v = v := by
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ (mem_chart_source V x),
      TangentBundle.symmL_trivializationAt_eq_core (b₀ := x₀) (b := x) (mem_chart_source V x)]
    exact (tangentBundleCore 𝓘(ℝ, V) U).coordChange_self _ _ (mem_chart_source V x) v
  have hread (x : U) (b : TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
      inCoordinates V (TangentSpace 𝓘(ℝ, V)) (V →L[ℝ] ℝ)
        (fun y ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) x₀ x x₀ x b = b := by
    ext v w
    rw [inCoordinates_apply_eq₂ (mem_chart_source V x) (mem_chart_source V x) (by trivial)]
    simp [hinv]
    rfl
  refine (contMDiffAt_hom_bundle _).trans ((and_iff_right contMDiffAt_id).trans ?_)
  rw [Iff.of_eq (congrArg (ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) n · x₀)
    (funext fun x ↦ hread x (g x)))]
  exact contMDiffAt_subtype_iff.trans contMDiffAt_iff_contDiffAt

end TopologicalSpace.Opens

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms ``TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff).filter
    fun ax => !allowed.contains ax
  unless extra.isEmpty do throwError "Unexpected axioms in the chart criterion: {extra}"
