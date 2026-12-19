/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Signature

/-!
# Pseudo-inner product spaces: nondegeneracy and the index

Nondegeneracy in each slot gives algebraic criteria for the index of a real form.

## i. Overview

A pseudo-inner product is nondegenerate in either slot, and over `ℝ` it is a symmetric
nondegenerate bilinear form. This gives the algebraic identity behind the uniqueness of the
Levi-Civita connection in every signature. One vector of negative square forces a positive index,
and a positive definite form, in particular an inner product, has index `0`.

**Implementation notes**

Bilinearity of `pseudoInner` is a simp set here (`pseudoInner_add_left` and its siblings), as it
was for the pairing this library used before adopting the core class; the core and Mathlib's
`inner` leave these lemmas out of the default simp set.

## ii. Key results

* `PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero`,
  `PseudoInnerProductSpace.eq_zero_of_pseudoInner_right_eq_zero`: nondegeneracy in each slot.
* `PseudoInnerProductSpace.toBilinForm_isSymm`,
  `PseudoInnerProductSpace.toBilinForm_nondegenerate`: over `ℝ` the form is a symmetric
  nondegenerate bilinear form.
* `PseudoInnerProductSpace.eq_zero_of_symm_of_antisymm`: a symmetric map whose pairing is
  antisymmetric in the outer slots vanishes.
* `PseudoInnerProductSpace.one_le_index_of_neg`, `one_le_coindex_of_pos`,
  `exists_inner_self_neg_of_index_ne_zero`, `exists_inner_self_pos_of_coindex_ne_zero`: a vector
  of negative (positive) square exists exactly when the index (coindex) is positive.
* `PseudoInnerProductSpace.index_eq_zero_of_posDef`,
  `PseudoInnerProductSpace.index_eq_zero_of_innerProductSpace`: positive definite forms have
  index `0`.

## iii. Table of contents

- A. Nondegeneracy and the index

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press,
  1983, chapter 2.
-/

/-!
## A. Nondegeneracy and the index
-/

@[expose] public section

open Module QuadraticMap

namespace PseudoInnerProductSpace

section Generic

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PseudoInnerProductSpace 𝕜 E]

/-- A vector pairing to zero with every vector is zero. -/
lemma eq_zero_of_pseudoInner_eq_zero {v : E} (h : ∀ w, pseudoInner 𝕜 v w = 0) : v = 0 :=
  PseudoInnerProductSpace.pseudoInner_nondegenerate v h

/-- A vector to which every vector pairs to zero is zero. -/
lemma eq_zero_of_pseudoInner_right_eq_zero {w : E} (h : ∀ v, pseudoInner 𝕜 v w = 0) : w = 0 :=
  eq_zero_of_pseudoInner_eq_zero fun v ↦ pseudoInner_eq_zero_symm.mp (h v)

attribute [simp] pseudoInner_add_left pseudoInner_add_right pseudoInner_sub_left
  pseudoInner_sub_right pseudoInner_smul_left pseudoInner_smul_right

end Generic

section InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- On an inner product space the form of `InnerProductSpace.toPseudoInnerProductSpace` is
Mathlib's `innerSL`. -/
@[simp]
lemma pseudoInnerSL_eq_innerSL : (pseudoInnerSL : F →L⋆[𝕜] F →L[𝕜] 𝕜) = innerSL 𝕜 :=
  rfl

end InnerProductSpace

section Real

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-- A map `S` symmetric in its two arguments with `⟪S u v, w⟫ = -⟪S w v, u⟫` vanishes; only
symmetry and nondegeneracy of the form are used. Applied to the difference of two torsion-free
metric connections, this is the uniqueness of the Levi-Civita connection in every signature. -/
lemma eq_zero_of_symm_of_antisymm {S : E → E → E} (hsymm : ∀ u v, S u v = S v u)
    (hanti : ∀ u v w, pseudoInner ℝ (S u v) w = -pseudoInner ℝ (S w v) u) (u v : E) :
    S u v = 0 := by
  refine eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_
  have h1 := hanti u v w
  have h2 : pseudoInner ℝ (S w v) u = pseudoInner ℝ (S v w) u := by rw [hsymm w v]
  have h3 := hanti v w u
  have h4 : pseudoInner ℝ (S u w) v = pseudoInner ℝ (S w u) v := by rw [hsymm u w]
  have h5 := hanti w u v
  have h6 : pseudoInner ℝ (S v u) w = pseudoInner ℝ (S u v) w := by rw [hsymm v u]
  linarith

/-- Over `ℝ` the form is a symmetric bilinear form. -/
lemma toBilinForm_isSymm : (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm.IsSymm :=
  ⟨fun v w ↦ real_pseudoInner_comm w v⟩

/-- Over `ℝ` the form is a nondegenerate bilinear form. -/
lemma toBilinForm_nondegenerate :
    (pseudoInnerSL (𝕜 := ℝ) (E := E)).toBilinForm.Nondegenerate :=
  ⟨fun _ hv ↦ eq_zero_of_pseudoInner_eq_zero hv, fun _ hw ↦ eq_zero_of_pseudoInner_right_eq_zero hw⟩

variable (E) in
lemma index_def : index E = sigNeg (toQuadraticForm E) :=
  rfl

variable (E) in
lemma coindex_def : coindex E = sigPos (toQuadraticForm E) :=
  rfl

/-- Positive index is witnessed by a vector of negative square, the converse of
`one_le_index_of_neg`: a maximal negative definite subspace is nonzero. -/
lemma exists_inner_self_neg_of_index_ne_zero (h : index E ≠ 0) :
    ∃ v : E, pseudoInner ℝ v v < 0 := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_index_pos (Nat.pos_of_ne_zero h)
  obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q := toQuadraticForm E)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun hbot ↦ by
    rw [hbot, finrank_bot] at hW
    exact h hW.symm
  have hlt := hneg ⟨w, hwW⟩ fun hw ↦ hw0 (congrArg Subtype.val hw)
  simp only [QuadraticMap.restrict_apply, neg_apply, toQuadraticForm_apply] at hlt
  exact ⟨w, neg_pos.mp hlt⟩

/-- Positive coindex is witnessed by a vector of positive square, the converse of
`one_le_coindex_of_pos`: a maximal positive definite subspace is nonzero. -/
lemma exists_inner_self_pos_of_coindex_ne_zero (h : coindex E ≠ 0) :
    ∃ v : E, 0 < pseudoInner ℝ v v := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_coindex_pos (Nat.pos_of_ne_zero h)
  obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q := toQuadraticForm E)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun hbot ↦ by
    rw [hbot, finrank_bot] at hW
    exact h hW.symm
  have hlt := hpos ⟨w, hwW⟩ fun hw ↦ hw0 (congrArg Subtype.val hw)
  simp only [QuadraticMap.restrict_apply, toQuadraticForm_apply] at hlt
  exact ⟨w, hlt⟩

variable [FiniteDimensional ℝ E]

/-- One vector of negative square already forces positive index: the form is not Riemannian. -/
lemma one_le_index_of_neg {v : E} (hv : v ≠ 0) (h : pseudoInner ℝ v v < 0) : 1 ≤ index E := by
  have key : Module.finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ sigNeg (toQuadraticForm E) := by
    refine le_sigNeg_of_negDef _ fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hx (Subtype.ext (by simpa using hc.symm))
    have hval : toQuadraticForm E (x : E) = c * c * pseudoInner ℝ v v := by
      rw [← hc, ← toQuadraticForm_apply E v, QuadraticMap.map_smul]
      simp [smul_eq_mul]
    simp only [QuadraticMap.restrict_apply, neg_apply, hval]
    nlinarith [mul_self_pos.mpr hc0]
  rwa [finrank_span_singleton hv] at key

/-- One vector of positive square already forces positive coindex. -/
lemma one_le_coindex_of_pos {v : E} (hv : v ≠ 0) (h : 0 < pseudoInner ℝ v v) :
    1 ≤ coindex E := by
  have key : Module.finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ sigPos (toQuadraticForm E) := by
    refine le_sigPos_of_posDef _ fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hx (Subtype.ext (by simpa using hc.symm))
    have hval : toQuadraticForm E (x : E) = c * c * pseudoInner ℝ v v := by
      rw [← hc, ← toQuadraticForm_apply E v, QuadraticMap.map_smul]
      simp [smul_eq_mul]
    rw [QuadraticMap.restrict_apply, hval]
    exact mul_pos (mul_self_pos.mpr hc0) h
  rwa [finrank_span_singleton hv] at key

/-- A positive definite form has index `0`. -/
lemma index_eq_zero_of_posDef (h : (toQuadraticForm E).PosDef) : index E = 0 := by
  obtain ⟨W, hW, hWneg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q := toQuadraticForm E)
  have hWbot : W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hxW : (⟨x, hx⟩ : W) ≠ 0 := fun hcontra ↦ hx0 (congrArg Subtype.val hcontra)
    have hlt : toQuadraticForm E x < 0 := by
      have := hWneg _ hxW
      simp only [QuadraticMap.restrict_apply, neg_apply] at this
      linarith
    exact absurd (h x hx0) (by linarith)
  simp [index, ← hW, hWbot]

end Real

/-- A finite-dimensional real inner product space has index `0`. -/
@[simp]
lemma index_eq_zero_of_innerProductSpace (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : index F = 0 :=
  index_eq_zero_of_posDef fun v hv ↦ by
    simpa using real_inner_self_pos.mpr hv

end PseudoInnerProductSpace
