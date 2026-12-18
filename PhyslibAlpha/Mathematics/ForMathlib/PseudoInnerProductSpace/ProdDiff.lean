/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Lemmas

/-!
# The standard indefinite model

For real inner product spaces `F` and `G`, the form
`⟪(f, g), (f', g')⟫ = ⟪f, f'⟫ - ⟪g, g'⟫` defines a pseudo-inner product on `F × G`.

## i. Overview

When both factors are finite-dimensional the coindex is `finrank ℝ F` and the index is
`finrank ℝ G`. Thus every finite signature occurs. With `F := ℝ` and `G` finite-dimensional,
the coindex is one. Taking `G := EuclideanSpace ℝ (Fin 3)` gives Minkowski space with positive
time direction. Swapping the factors gives O'Neill's convention.

* `PseudoInnerProductSpace.prodDiffSL`, `PseudoInnerProductSpace.prodDiff`: the form and the
  pseudo-inner product structure it defines on `F × G`.

## ii. Key results

* `PseudoInnerProductSpace.coindex_prodDiff`, `PseudoInnerProductSpace.index_prodDiff`: the
  signature of the model.

## iii. Table of contents

- A. The standard indefinite model

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Lemmas`
-/

/-!
## A. The standard indefinite model
-/

@[expose] public section

open Module QuadraticMap

namespace PseudoInnerProductSpace

variable (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The continuous bilinear form `(v, w) ↦ ⟪v.1, w.1⟫ - ⟪v.2, w.2⟫` on `F × G`. -/
noncomputable def prodDiffSL : (F × G) →L[ℝ] (F × G) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ F G).precomp ℝ).comp
      ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ F G)) -
    ((ContinuousLinearMap.snd ℝ F G).precomp ℝ).comp
      ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ F G))

@[simp]
lemma prodDiffSL_apply (v w : F × G) :
    prodDiffSL F G v w = inner ℝ v.1 w.1 - inner ℝ v.2 w.2 :=
  rfl

lemma prodDiffSL_symm (v w : F × G) : prodDiffSL F G v w = prodDiffSL F G w v := by
  rw [prodDiffSL_apply, prodDiffSL_apply, real_inner_comm w.1 v.1, real_inner_comm w.2 v.2]

lemma prodDiffSL_nondegenerate (v : F × G) (hv : ∀ w, prodDiffSL F G v w = 0) : v = 0 := by
  have h := hv (v.1, -v.2)
  simp only [prodDiffSL_apply, inner_neg_right, sub_neg_eq_add] at h
  have h1 : (0 : ℝ) ≤ inner ℝ v.1 v.1 := real_inner_self_nonneg
  have h2 : (0 : ℝ) ≤ inner ℝ v.2 v.2 := real_inner_self_nonneg
  have e1 : v.1 = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.mp (by linarith)
  have e2 : v.2 = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.mp (by linarith)
  exact Prod.ext e1 e2

/-- The pseudo-inner product `⟪(f, g), (f', g')⟫ = ⟪f, f'⟫ - ⟪g, g'⟫` on `F × G`, of coindex
`finrank ℝ F` and index `finrank ℝ G` (`coindex_prodDiff`, `index_prodDiff`).

A `def`, used through `letI`: as an instance it would impose this indefinite form on every product
of inner product spaces. -/
noncomputable abbrev prodDiff : PseudoInnerProductSpace ℝ (F × G) where
  pseudoInnerSL := prodDiffSL F G
  pseudoInner_conj_symm v w := prodDiffSL_symm F G w v
  pseudoInner_nondegenerate := prodDiffSL_nondegenerate F G

@[simp]
lemma prodDiff_pseudoInner (v w : F × G) :
    letI := prodDiff F G
    pseudoInner ℝ v w = inner ℝ v.1 w.1 - inner ℝ v.2 w.2 :=
  rfl

section Signature

/-- The first factor of `F × G` is a positive definite subspace of the model. -/
lemma posDef_restrict_fst :
    letI := prodDiff F G
    ((toQuadraticForm (F × G)).restrict (Submodule.fst ℝ F G)).PosDef := by
  let _ := prodDiff F G
  rintro ⟨v, hv⟩ hne
  have hv2 : v.2 = 0 := by simpa [Submodule.fst] using hv
  have hv1 : v.1 ≠ 0 := fun h ↦ hne (Subtype.ext (Prod.ext h hv2))
  simpa [QuadraticMap.restrict_apply, hv2] using real_inner_self_pos.mpr hv1

/-- The second factor of `F × G` is a negative definite subspace of the model. -/
lemma posDef_restrict_snd :
    letI := prodDiff F G
    ((-toQuadraticForm (F × G)).restrict (Submodule.snd ℝ F G)).PosDef := by
  let _ := prodDiff F G
  rintro ⟨v, hv⟩ hne
  have hv1 : v.1 = 0 := by simpa [Submodule.snd] using hv
  have hv2 : v.2 ≠ 0 := fun h ↦ hne (Subtype.ext (Prod.ext hv1 h))
  simpa [QuadraticMap.restrict_apply, hv1] using real_inner_self_pos.mpr hv2

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- The model realises every signature. The positive part of `F × G` has dimension
`finrank ℝ F`. -/
lemma coindex_prodDiff :
    letI := prodDiff F G
    coindex (F × G) = Module.finrank ℝ F := by
  let _ := prodDiff F G
  have hF : Module.finrank ℝ F ≤ coindex (F × G) := by
    have h := le_sigPos_of_posDef (toQuadraticForm (F × G)) (posDef_restrict_fst F G)
    rwa [(Submodule.fstEquiv ℝ F G).finrank_eq] at h
  have hG : Module.finrank ℝ G ≤ index (F × G) := by
    have h := le_sigNeg_of_negDef (toQuadraticForm (F × G)) (posDef_restrict_snd F G)
    rwa [(Submodule.sndEquiv ℝ F G).finrank_eq] at h
  have hsum := coindex_add_index_eq_finrank (F × G)
  rw [Module.finrank_prod] at hsum
  lia

/-- The negative part of `F × G` has dimension `finrank ℝ G`; in particular every index is
attained, so `PseudoInnerProductSpace` is non-vacuous in every signature. -/
lemma index_prodDiff :
    letI := prodDiff F G
    index (F × G) = Module.finrank ℝ G := by
  let _ := prodDiff F G
  have hsum := coindex_add_index_eq_finrank (F × G)
  rw [Module.finrank_prod, coindex_prodDiff] at hsum
  lia

end Signature

end PseudoInnerProductSpace
