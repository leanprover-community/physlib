/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.Musical
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.ProdDiff
public import PhyslibAlpha.Mathematics.ForMathlib.PseudoInnerProductSpace.QuadraticForm
public import PhyslibAlpha.Mathematics.ForMathlib.LinearAlgebra.Matrix.IndefiniteOrthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The pseudo-inner product of signature `(p, q)`

`PseudoInnerProductSpace.ofIndefiniteDiagonal p q` is the form `⟪x, y⟫ = x ⬝ᵥ η y` on `p ⊕ q → ℝ`,
with `η = LieAlgebra.Orthogonal.indefiniteDiagonal p q ℝ`: `Matrix.toBilin' η` through
`PseudoInnerProductSpace.ofBilinForm`.

## i. Overview

It is the model space of the indefinite orthogonal group:
`A ∈ Matrix.indefiniteOrthogonalGroup p q ℝ` exactly when `x ↦ A x` preserves the form, and
`X ∈ LieAlgebra.Orthogonal.so' p q ℝ` exactly when `x ↦ X x` is skew-adjoint for it, both in
Mathlib's language of bilinear forms (`LinearMap.IsOrthogonal`, `LinearMap.IsSkewAdjoint`). Its
signature is `(card p, card q)`, so `p = Unit` is Minkowski space in the convention `(+, -, …, -)`
of `PseudoRiemannian.IsLorentzian`, and `q = Unit` is Minkowski space in O'Neill's convention
`(-, +, …, +)`, the ambient space of de Sitter space there.

The structure is a `def`, used through `letI` or `attribute [local instance]` as
`PseudoInnerProductSpace.prodDiff` is: `p ⊕ q → ℝ` carries no inner product, so no diamond arises,
but a global instance would attach this signature to every function space on a sum type.

* `PseudoInnerProductSpace.ofIndefiniteDiagonal p q`: the form `x ⬝ᵥ η y` on `p ⊕ q → ℝ`.

## ii. Key results

* `PseudoInnerProductSpace.ofIndefiniteDiagonal_inner`: `⟪x, y⟫ = x ⬝ᵥ η y`.
* `PseudoInnerProductSpace.ofIndefiniteDiagonal_eq_ofQuadraticForm`: it is `ofQuadraticForm` of
  the weighted sum of squares with weights `+1` on `p` and `-1` on `q`.
* `PseudoInnerProductSpace.coindex_ofIndefiniteDiagonal`,
  `PseudoInnerProductSpace.index_ofIndefiniteDiagonal`: the signature is `(card p, card q)`.
* `Matrix.mem_indefiniteOrthogonalGroup_iff_isOrthogonal`: `O(p, q)` is the group of linear
  isometries of the form.
* `Matrix.mem_so'_iff_isSkewAdjoint`: `so' p q` is the Lie algebra of skew-adjoint maps.

## iii. Table of contents

- A. The pseudo-inner product of signature `(p, q)`

## iv. References

* `Mathlib.LinearAlgebra.Matrix.BilinearForm`
* `Mathlib.LinearAlgebra.Matrix.SesquilinearForm`
-/

/-!
## A. The pseudo-inner product of signature `(p, q)`
-/

@[expose] public section

open Matrix Module LieAlgebra.Orthogonal

namespace PseudoInnerProductSpace

variable (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The bilinear form of `indefiniteDiagonal p q ℝ` is symmetric. -/
lemma isSymm_toBilin'_indefiniteDiagonal :
    (Matrix.toBilin' (indefiniteDiagonal p q ℝ)).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec,
      ← vecMul_transpose, transpose_indefiniteDiagonal, dotProduct_comm]

/-- The bilinear form of `indefiniteDiagonal p q ℝ` is nondegenerate. -/
lemma nondegenerate_toBilin'_indefiniteDiagonal :
    (Matrix.toBilin' (indefiniteDiagonal p q ℝ)).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by
    rw [det_indefiniteDiagonal]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The pseudo-inner product of signature `(p, q)` on `p ⊕ q → ℝ`: `⟪x, y⟫ = x ⬝ᵥ η y` with
`η = indefiniteDiagonal p q ℝ` (`ofIndefiniteDiagonal_inner`), so `p` coordinates are positive and
`q` negative. Use it through `letI`, as `prodDiff`. -/
@[reducible] noncomputable def ofIndefiniteDiagonal : PseudoInnerProductSpace ℝ (p ⊕ q → ℝ) :=
  ofBilinForm (Matrix.toBilin' (indefiniteDiagonal p q ℝ))
    ⟨LinearMap.BilinForm.isSymm_def.mp (isSymm_toBilin'_indefiniteDiagonal p q)⟩
    (nondegenerate_toBilin'_indefiniteDiagonal p q).1

variable {p q}

lemma ofIndefiniteDiagonal_inner (x y : p ⊕ q → ℝ) :
    letI := ofIndefiniteDiagonal p q
    pseudoInner ℝ x y = x ⬝ᵥ (indefiniteDiagonal p q ℝ *ᵥ y) :=
  Matrix.toBilin'_apply' _ x y

lemma ofIndefiniteDiagonal_toBilinForm :
    letI := ofIndefiniteDiagonal p q
    (pseudoInnerSL (𝕜 := ℝ) (E := p ⊕ q → ℝ)).toBilinForm =
      Matrix.toBilin' (indefiniteDiagonal p q ℝ) :=
  rfl


section Signature

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] in
/-- The weights `+1` on `p` and `-1` on `q` of the diagonal of `indefiniteDiagonal p q ℝ`. -/
lemma indefiniteDiagonal_weight_ne_zero (i : p ⊕ q) :
    (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) : p ⊕ q → ℝ) i ≠ 0 := by
  rcases i with i | i <;> simp

/-- The form of signature `(p, q)` is the quadratic-form metric of `∑_p xᵢ² - ∑_q xⱼ²`:
`ofIndefiniteDiagonal p q = ofQuadraticForm (weightedSumSquares ℝ (±1))`, since the polar form of a
weighted sum of squares is its diagonal matrix (`QuadraticForm.associated_weightedSumSquares`). -/
lemma ofIndefiniteDiagonal_eq_ofQuadraticForm :
    ofIndefiniteDiagonal p q = ofQuadraticForm
      (QuadraticMap.weightedSumSquares ℝ (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) : p ⊕ q → ℝ))
      (QuadraticForm.nondegenerate_associated_weightedSumSquares_iff.mpr
        indefiniteDiagonal_weight_ne_zero) :=
  (ofQuadraticForm_eq_ofBilinForm _ _ (isSymm_toBilin'_indefiniteDiagonal p q)
    (nondegenerate_toBilin'_indefiniteDiagonal p q)
    (QuadraticForm.associated_weightedSumSquares _)).symm

attribute [local instance] ofIndefiniteDiagonal

variable (p q) in
/-- The form of signature `(p, q)` has coindex `card p` and index `card q`: the positive and
negative weights of `ofIndefiniteDiagonal_eq_ofQuadraticForm` sit on `p` and on `q`
(`index_ofQuadraticForm_weightedSumSquares`). -/
lemma coindex_ofIndefiniteDiagonal_and_index_ofIndefiniteDiagonal :
    coindex (p ⊕ q → ℝ) = Fintype.card p ∧ index (p ⊕ q → ℝ) = Fintype.card q := by
  have hpos : {i : p ⊕ q | 0 < (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) : p ⊕ q → ℝ) i} =
      Set.range Sum.inl := by
    ext i
    rcases i with i | i <;> simp
  have hneg : {i : p ⊕ q | (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) : p ⊕ q → ℝ) i < 0} =
      Set.range Sum.inr := by
    ext i
    rcases i with i | i <;> simp
  rw [ofIndefiniteDiagonal_eq_ofQuadraticForm]
  refine ⟨(coindex_ofQuadraticForm_weightedSumSquares indefiniteDiagonal_weight_ne_zero).trans ?_,
    (index_ofQuadraticForm_weightedSumSquares indefiniteDiagonal_weight_ne_zero).trans ?_⟩
  · rw [hpos, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
  · rw [hneg, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

variable (p q) in
/-- The form of signature `(p, q)` has coindex `card p`. -/
lemma coindex_ofIndefiniteDiagonal : coindex (p ⊕ q → ℝ) = Fintype.card p :=
  (coindex_ofIndefiniteDiagonal_and_index_ofIndefiniteDiagonal p q).1

variable (p q) in
/-- The form of signature `(p, q)` has index `card q`; for `q = Unit` it is Lorentzian in
O'Neill's convention `(-, +, …, +)`. -/
lemma index_ofIndefiniteDiagonal : index (p ⊕ q → ℝ) = Fintype.card q :=
  (coindex_ofIndefiniteDiagonal_and_index_ofIndefiniteDiagonal p q).2

end Signature

end PseudoInnerProductSpace

namespace Matrix

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal

/-- `O(p, q)` is the group of linear isometries of the form of signature `(p, q)`, in
Mathlib's language of bilinear forms: `A ∈ O(p, q)` iff `x ↦ A x` preserves `⟪·, ·⟫`. -/
lemma mem_indefiniteOrthogonalGroup_iff_isOrthogonal {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} :
    A ∈ indefiniteOrthogonalGroup p q ℝ ↔
      (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := p ⊕ q → ℝ)).toBilinForm.IsOrthogonal
        (A *ᵥ ·) := by
  rw [mem_indefiniteOrthogonalGroup_iff_dotProduct,
    PseudoInnerProductSpace.ofIndefiniteDiagonal_toBilinForm]
  simp only [LinearMap.IsOrthogonal, Matrix.toBilin'_apply']

/-- `so' p q` is the Lie algebra of skew-adjoint maps of the form of signature `(p, q)`:
`X ∈ so' p q ℝ` iff `⟪X x, y⟫ = -⟪x, X y⟫`. -/
lemma mem_so'_iff_isSkewAdjoint {X : Matrix (p ⊕ q) (p ⊕ q) ℝ} :
    X ∈ so' p q ℝ ↔
      LinearMap.IsSkewAdjoint
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := p ⊕ q → ℝ)).toBilinForm (X *ᵥ ·) := by
  rw [mem_so', PseudoInnerProductSpace.ofIndefiniteDiagonal_toBilinForm]
  have hform (x y : p ⊕ q → ℝ) :
      (X *ᵥ x) ⬝ᵥ (indefiniteDiagonal p q ℝ *ᵥ y) =
        x ⬝ᵥ ((Xᵀ * indefiniteDiagonal p q ℝ) *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec x Xᵀ, vecMul_transpose]
  have hform' (x y : p ⊕ q → ℝ) :
      x ⬝ᵥ (indefiniteDiagonal p q ℝ *ᵥ -(X *ᵥ y)) =
        x ⬝ᵥ ((-(indefiniteDiagonal p q ℝ * X)) *ᵥ y) := by
    rw [mulVec_neg, neg_mulVec, mulVec_mulVec]
  simp only [LinearMap.IsSkewAdjoint, LinearMap.IsAdjointPair, Matrix.toBilin'_apply',
    Pi.neg_apply, hform, hform']
  refine ⟨fun h x y ↦ by rw [h], fun h ↦ ?_⟩
  ext i j
  simpa [mulVec_single_one] using h (Pi.single i 1) (Pi.single j 1)

end Matrix
