/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.QuadraticForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.QuadraticForm.Radical
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.QuadraticForm.Isometry
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Pseudo-inner products from quadratic forms

A real quadratic form `Q` with nondegenerate polar form, on a finite-dimensional Hausdorff
topological vector space `E`, is a pseudo-inner product.

## i. Overview

`PseudoInnerProductSpace.ofQuadraticForm`
is `ofBilinForm (associated Q)`, so `⟪x, y⟫ = associated Q x y` holds by `rfl`; the quadratic form
of the pairing is `Q`, and the inertia indices are those of Sylvester's law, `index = sigNeg Q` and
`coindex = sigPos Q`. For a weighted sum of squares `∑ wᵢ xᵢ²` with no zero weight
(`QuadraticForm.nondegenerate_associated_weightedSumSquares_iff`) they count the negative and the
positive weights. Coordinate Minkowski space, `w = (-1, 1, …, 1)` on `ι → ℝ`, is the case whose
pseudosphere `{Q = 1}` is de Sitter space.

It is the one construction from a form: `ofBilinForm B` is `ofQuadraticForm` of the quadratic form
of `B` (`ofBilinForm_eq_ofQuadraticForm`), and `ofQuadraticForm Q` is `ofBilinForm B` for every
`B` with `associated Q = B` (`ofQuadraticForm_eq_ofBilinForm`). For `∑ wᵢ xᵢ²` the polar form is
`x ⬝ᵥ diag w *ᵥ y` (`ofQuadraticForm_weightedSumSquares_inner`), so a diagonal model such as the
signature-`(p, q)` form `x ⬝ᵥ η y` is the instance at `w = diag η`.

Like `ofBilinForm` and `prodDiff`, this is a `def` and not an instance: a coordinate space carries
many forms. Install it with `letI` or as a scoped instance; the pairing then unfolds to
`associated Q` by `rfl`.

* `PseudoInnerProductSpace.ofQuadraticForm`: the pseudo-inner product `associated Q`.

## ii. Key results

* `PseudoInnerProductSpace.ofQuadraticForm_inner`, `ofQuadraticForm_inner_self`,
  `toQuadraticForm_ofQuadraticForm`: the pairing is `associated Q` and its quadratic form is `Q`.
* `PseudoInnerProductSpace.ofQuadraticForm_eq_ofBilinForm`, `ofBilinForm_eq_ofQuadraticForm`: the
  constructions from bilinear and quadratic forms agree.
* `PseudoInnerProductSpace.ofQuadraticForm_weightedSumSquares_inner`: for `∑ wᵢ xᵢ²`,
  `⟪x, y⟫ = x ⬝ᵥ diag w *ᵥ y`.
* `PseudoInnerProductSpace.index_ofQuadraticForm`, `coindex_ofQuadraticForm`: the indices are
  `sigNeg Q` and `sigPos Q`.
* `PseudoInnerProductSpace.index_ofQuadraticForm_weightedSumSquares`,
  `coindex_ofQuadraticForm_weightedSumSquares`: for `∑ wᵢ xᵢ²` they count the negative and the
  positive weights.
* `PseudoInnerProductSpace.associated_toQuadraticForm`: the polar form of `⟪v, v⟫` is the pairing.
* `PseudoInnerProductSpace.exists_linearEquiv_inner_eq`: **Sylvester's classification**, spaces of
  the same finite dimension and index are linearly isometric.

## iii. Table of contents

- A. Pseudo-inner products from quadratic forms
- B. Sylvester's classification

## iv. References

* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical`
* `PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff`
* `PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.QuadraticForm.Basic`
-/

/-!
## A. Pseudo-inner products from quadratic forms
-/

@[expose] public section

open QuadraticMap
open scoped Matrix

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- The pseudo-inner product of a quadratic form: `⟪x, y⟫ = associated Q x y`, by `rfl`, for a
real quadratic form whose polar form is nondegenerate. This is `ofBilinForm (associated Q)`;
continuity is automatic in finite dimension. -/
@[reducible] noncomputable def ofQuadraticForm (Q : QuadraticForm ℝ E)
    (hQ : (associated Q).Nondegenerate) : PseudoInnerProductSpace ℝ E :=
  ofBilinForm (associated Q) ⟨QuadraticMap.associated_isSymm ℝ Q⟩ hQ.1

variable (Q : QuadraticForm ℝ E) (hQ : (associated Q).Nondegenerate)

/-- The pairing of `ofQuadraticForm Q` is the polar form of `Q`, by definition. -/
lemma ofQuadraticForm_inner (x y : E) :
    letI := ofQuadraticForm Q hQ
    pseudoInner ℝ x y = associated Q x y :=
  rfl

/-- The square of a vector under `ofQuadraticForm Q` is `Q x`. -/
lemma ofQuadraticForm_inner_self (x : E) :
    letI := ofQuadraticForm Q hQ
    pseudoInner ℝ x x = Q x :=
  associated_eq_self_apply ℝ Q x

/-- The quadratic form of `ofQuadraticForm Q` is `Q`. -/
lemma toQuadraticForm_ofQuadraticForm :
    letI := ofQuadraticForm Q hQ
    toQuadraticForm E = Q :=
  letI := ofQuadraticForm Q hQ
  QuadraticMap.ext fun x ↦ (toQuadraticForm_apply E x).trans (ofQuadraticForm_inner_self Q hQ x)

/-- `ofQuadraticForm Q` is `ofBilinForm B` for any symmetric nondegenerate `B` equal to the polar
form of `Q`: the two constructions agree, so a model built from a bilinear form is an instance. -/
lemma ofQuadraticForm_eq_ofBilinForm {B : LinearMap.BilinForm ℝ E} (hs : B.IsSymm)
    (hn : B.Nondegenerate) (hQB : associated Q = B) :
    ofQuadraticForm Q hQ = ofBilinForm B ⟨LinearMap.BilinForm.isSymm_def.mp hs⟩ hn.1 := by
  subst hQB
  rfl

/-- `ofBilinForm B` is `ofQuadraticForm` of the quadratic form of `B`: a symmetric `B` is the
polar form of `x ↦ B x x` (`associated_left_inverse`). -/
lemma ofBilinForm_eq_ofQuadraticForm (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm)
    (hn : B.Nondegenerate) :
    ofBilinForm B ⟨LinearMap.BilinForm.isSymm_def.mp hs⟩ hn.1 = ofQuadraticForm B.toQuadraticMap
      (by rwa [associated_left_inverse ℝ (LinearMap.BilinForm.isSymm_def.mp hs)]) :=
  (ofQuadraticForm_eq_ofBilinForm _ _ hs hn
    (associated_left_inverse ℝ (LinearMap.BilinForm.isSymm_def.mp hs))).symm

/-- The index of `ofQuadraticForm Q` is the negative inertia `sigNeg Q`. -/
lemma index_ofQuadraticForm :
    letI := ofQuadraticForm Q hQ
    index E = sigNeg Q :=
  congrArg sigNeg (toQuadraticForm_ofQuadraticForm Q hQ)

/-- The coindex of `ofQuadraticForm Q` is the positive inertia `sigPos Q`. -/
lemma coindex_ofQuadraticForm :
    letI := ofQuadraticForm Q hQ
    coindex E = sigPos Q :=
  congrArg sigPos (toQuadraticForm_ofQuadraticForm Q hQ)

section WeightedSumSquares

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, w i ≠ 0)

/-- The pairing of `∑ wᵢ xᵢ²` is `x ⬝ᵥ diag w *ᵥ y`
(`QuadraticForm.associated_weightedSumSquares`). -/
lemma ofQuadraticForm_weightedSumSquares_inner [DecidableEq ι] (x y : ι → ℝ) :
    letI := ofQuadraticForm (weightedSumSquares ℝ w)
      (QuadraticForm.nondegenerate_associated_weightedSumSquares_iff.mpr hw)
    pseudoInner ℝ x y = x ⬝ᵥ (Matrix.diagonal w *ᵥ y) := by
  rw [ofQuadraticForm_inner, QuadraticForm.associated_weightedSumSquares, Matrix.toBilin'_apply']

/-- The index of `∑ wᵢ xᵢ²` counts the negative weights (Mathlib's
`QuadraticForm.sigNeg_weightedSumSquares`). -/
lemma index_ofQuadraticForm_weightedSumSquares :
    letI := ofQuadraticForm (weightedSumSquares ℝ w)
      (QuadraticForm.nondegenerate_associated_weightedSumSquares_iff.mpr hw)
    index (ι → ℝ) = {i | w i < 0}.ncard :=
  (index_ofQuadraticForm _ _).trans (QuadraticForm.sigNeg_weightedSumSquares (𝕜 := ℝ))

/-- The coindex of `∑ wᵢ xᵢ²` counts the positive weights (Mathlib's
`QuadraticForm.sigPos_weightedSumSquares`). -/
lemma coindex_ofQuadraticForm_weightedSumSquares :
    letI := ofQuadraticForm (weightedSumSquares ℝ w)
      (QuadraticForm.nondegenerate_associated_weightedSumSquares_iff.mpr hw)
    coindex (ι → ℝ) = {i | 0 < w i}.ncard :=
  (coindex_ofQuadraticForm _ _).trans (QuadraticForm.sigPos_weightedSumSquares (𝕜 := ℝ))

end WeightedSumSquares

/-!
## B. Sylvester's classification
-/

section Classification

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [PseudoInnerProductSpace ℝ F]

/-- The polar form of `v ↦ ⟪v, v⟫` is the pairing. -/
lemma associated_toQuadraticForm (u w : E) :
    QuadraticMap.associated (R := ℝ) (toQuadraticForm E) u w = pseudoInner ℝ u w := by
  rw [QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul]
  simp only [toQuadraticForm_apply, pseudoInner_add_left, pseudoInner_add_right,
    real_pseudoInner_comm u w, smul_eq_mul,
    invOf_eq_inv]
  ring

variable (E) in
/-- The polar form of `v ↦ ⟪v, v⟫` is nondegenerate. -/
lemma separatingLeft_associated_toQuadraticForm :
    (QuadraticMap.associated (R := ℝ) (toQuadraticForm E)).SeparatingLeft :=
  fun u hu ↦ eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ by
    rw [← associated_toQuadraticForm]
    exact hu w

/-- **Sylvester's classification of pseudo-inner products**: two finite-dimensional
pseudo-inner product spaces of the same dimension and the same index are linearly isometric
(`QuadraticForm.equivalent_of_finrank_eq_of_sigNeg_eq`). -/
lemma exists_linearEquiv_inner_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hidx : index E = index F) :
    ∃ L : E ≃ₗ[ℝ] F, ∀ u w : E, pseudoInner ℝ (L u) (L w) = pseudoInner ℝ u w := by
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_finrank_eq_of_sigNeg_eq
    (separatingLeft_associated_toQuadraticForm E) (separatingLeft_associated_toQuadraticForm F)
    hdim hidx
  refine ⟨e.toLinearEquiv, fun u w ↦ ?_⟩
  rw [← associated_toQuadraticForm, ← associated_toQuadraticForm]
  exact e.associated_map_map ℝ u w

end Classification

end PseudoInnerProductSpace
