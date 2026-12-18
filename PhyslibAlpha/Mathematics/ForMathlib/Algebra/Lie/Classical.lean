/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# The indefinite diagonal form and the dimensions of the orthogonal Lie algebras

`η = LieAlgebra.Orthogonal.indefiniteDiagonal p q R` is an involution (`η² = 1`, `ηᵀ = η`), its
form is `⟪v, w⟫ = Σₚ vᵢwᵢ - Σ_q vⱼwⱼ`, and `X ∈ so' p q R` iff `Xᵀ η = -(η X)`.

## i. Overview

Over a field in which `2 ≠ 0`, the orthogonal Lie algebra `so n` of skew-symmetric `n × n`
matrices has dimension `n (n - 1) / 2`: a skew-symmetric matrix has zero diagonal and is
determined by its entries above the diagonal, for any linear order on the index type. The
indefinite orthogonal Lie algebra `so' p q` has the same dimension `(p + q)(p + q - 1) / 2`, since
`X ↦ η X` maps the `η`-skew-adjoint matrices onto the skew-symmetric ones (`η² = 1`). For instance
`so' 1 4`, the Lie algebra of `SO₀(1, 4)`, has dimension `10`.

## ii. Key results

* `LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal`: `η² = 1`.
* `LieAlgebra.Orthogonal.dotProduct_indefiniteDiagonal_mulVec`: the form of `η` in coordinates.
* `LieAlgebra.Orthogonal.mem_so'`: `X ∈ so' p q R` iff `Xᵀ η = -(η X)`.
* `LieAlgebra.Orthogonal.finrank_so`: `so n` has dimension `n (n - 1) / 2`.
* `LieAlgebra.Orthogonal.finrank_so'`: `so' p q` has the dimension of `so (p ⊕ q)`.

## iii. Table of contents

- A. The indefinite diagonal form and the dimensions of the orthogonal Lie algebras

## iv. References

* `Mathlib.Algebra.Lie.Classical`
* `Mathlib.LinearAlgebra.Dimension.Constructions`
* `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`
-/

/-!
## A. The indefinite diagonal form and the dimensions of the orthogonal Lie algebras
-/

public section

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

section IndefiniteDiagonal

variable {p q R : Type*} [DecidableEq p] [DecidableEq q] [CommRing R]

@[simp]
lemma transpose_indefiniteDiagonal :
    (indefiniteDiagonal p q R)ᵀ = indefiniteDiagonal p q R :=
  diagonal_transpose _

variable [Fintype p] [Fintype q]

/-- `η² = 1`: `η` is an involution, so it is its own inverse. -/
@[simp]
lemma indefiniteDiagonal_mul_indefiniteDiagonal :
    indefiniteDiagonal p q R * indefiniteDiagonal p q R = 1 := by
  rw [indefiniteDiagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext (i | i) <;> simp

lemma inv_indefiniteDiagonal : (indefiniteDiagonal p q R)⁻¹ = indefiniteDiagonal p q R :=
  inv_eq_left_inv indefiniteDiagonal_mul_indefiniteDiagonal

lemma isUnit_indefiniteDiagonal : IsUnit (indefiniteDiagonal p q R) :=
  ⟨⟨_, _, indefiniteDiagonal_mul_indefiniteDiagonal, indefiniteDiagonal_mul_indefiniteDiagonal⟩,
    rfl⟩

lemma det_indefiniteDiagonal :
    (indefiniteDiagonal p q R).det = (-1) ^ Fintype.card q := by
  simp [indefiniteDiagonal, det_diagonal, Fintype.prod_sum_type]

/-- The form of signature `(p, q)` in coordinates: `⟪v, w⟫ = Σₚ vᵢwᵢ - Σ_q vⱼwⱼ`. -/
lemma dotProduct_indefiniteDiagonal_mulVec (v w : p ⊕ q → R) :
    v ⬝ᵥ (indefiniteDiagonal p q R *ᵥ w) =
      (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) - (v ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) := by
  simp [indefiniteDiagonal, mulVec_diagonal, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Membership in `so' p q R`: `X` is skew-adjoint for `η`, `Xᵀ η = -(η X)`. -/
lemma mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} :
    X ∈ so' p q R ↔ Xᵀ * indefiniteDiagonal p q R = -(indefiniteDiagonal p q R * X) := by
  rw [so', mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]

end IndefiniteDiagonal

variable {R : Type*} [Field R] [NeZero (2 : R)]

/-- `2 c = n (n - 1)` for the number `c` of pairs `i < j` in a linearly ordered finite type of
cardinality `n`: the off-diagonal pairs split into `i < j` and `j < i`, swapped by `Prod.swap`. -/
lemma _root_.Fintype.card_subtype_fst_lt_snd {n : Type*} [Fintype n] [LinearOrder n] :
    Fintype.card {x : n × n // x.1 < x.2} = Fintype.card n * (Fintype.card n - 1) / 2 := by
  classical
  have hswap : Fintype.card {x : n × n // x.1 < x.2} = Fintype.card {x : n × n // x.2 < x.1} :=
    Fintype.card_congr ((Equiv.prodComm n n).subtypeEquiv fun x => Iff.rfl)
  have hdiag : Fintype.card {x : n × n // x.1 = x.2} = Fintype.card n :=
    Fintype.card_congr
      { toFun := fun x => x.1.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := fun x => Subtype.ext (Prod.ext rfl x.2)
        right_inv := fun _ => rfl }
  have hoff : Fintype.card {x : n × n // x.1 ≠ x.2} =
      Fintype.card {x : n × n // x.1 < x.2} + Fintype.card {x : n × n // x.2 < x.1} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun x => if h : x.1.1 < x.1.2 then .inl ⟨x.1, h⟩
          else .inr ⟨x.1, lt_of_le_of_ne (not_lt.1 h) (Ne.symm x.2)⟩
        invFun := Sum.elim (fun x => ⟨x.1, x.2.ne⟩) (fun x => ⟨x.1, x.2.ne'⟩)
        left_inv := fun x => by by_cases h : x.1.1 < x.1.2 <;> simp [h]
        right_inv := by
          rintro (x | x)
          · simp [x.2]
          · simp [x.2.not_gt] }
  have hcompl : Fintype.card {x : n × n // x.1 ≠ x.2} =
      Fintype.card n * (Fintype.card n - 1) := by
    rw [Fintype.card_subtype_compl, hdiag, Fintype.card_prod, Nat.mul_sub_one]
  rw [hswap] at hoff
  rw [hswap, ← Nat.mul_div_cancel_left (Fintype.card {x : n × n // x.2 < x.1}) two_pos, two_mul,
    ← hoff, hcompl]

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The dimension of `so n` over a field with `2 ≠ 0` is `n (n - 1) / 2`: in any linear order
of `n`, a skew-symmetric matrix is determined by its entries above the diagonal, which are free. -/
lemma finrank_so : finrank R (so n R) = Fintype.card n * (Fintype.card n - 1) / 2 := by
  classical
  let : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have hskew {A : Matrix n n R} (hA : A ∈ so n R) (i j : n) : A i j = -A j i := by
    simpa using congr_fun₂ ((mem_so _ _ A).1 hA) j i
  have hdiag {A : Matrix n n R} (hA : A ∈ so n R) (i : n) : A i i = 0 := by
    have h := hskew hA i i
    have h2 : (2 : R) * A i i = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  let f : so n R →ₗ[R] ({x : n × n // x.1 < x.2} → R) :=
    { toFun := fun A x => (A : Matrix n n R) x.1.1 x.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun A hA => Subtype.ext <| Matrix.ext fun i j => ?_
    have h0 (i j : n) (h : i < j) : (A : Matrix n n R) i j = 0 := congr_fun hA ⟨(i, j), h⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact h0 i j h
    · exact hdiag A.2 i
    · rw [hskew A.2, h0 j i h, neg_zero]; rfl
  have hsurj : Function.Surjective f := by
    intro g
    let A : Matrix n n R := Matrix.of fun i j =>
      if h : i < j then g ⟨(i, j), h⟩ else if h' : j < i then -g ⟨(j, i), h'⟩ else 0
    have hA : A ∈ so n R := by
      rw [mem_so]
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [A, h, h.not_gt]
      · simp [A]
      · simp [A, h, h.not_gt]
    refine ⟨⟨A, hA⟩, funext fun x => ?_⟩
    change A x.1.1 x.1.2 = g x
    simp [A, x.2]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, finrank_fintype_fun_eq_card,
    Fintype.card_subtype_fst_lt_snd]

variable (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The dimension of `so' p q` is that of `so (p ⊕ q)`: `X ↦ η X` is a linear involution of
matrices mapping the `η`-skew-adjoint matrices onto the skew-symmetric ones. -/
lemma finrank_so' :
    finrank R (so' p q R) =
      (Fintype.card p + Fintype.card q) * (Fintype.card p + Fintype.card q - 1) / 2 := by
  have hη : indefiniteDiagonal p q R * indefiniteDiagonal p q R = 1 :=
    indefiniteDiagonal_mul_indefiniteDiagonal
  let e : Matrix (p ⊕ q) (p ⊕ q) R ≃ₗ[R] Matrix (p ⊕ q) (p ⊕ q) R :=
    LinearEquiv.ofInvolutive (LinearMap.mulLeft R (indefiniteDiagonal p q R)) fun X => by
      simp [← Matrix.mul_assoc, hη]
  have hmap : (so' p q R).toSubmodule.map (e : _ →ₗ[R] _) = (so (p ⊕ q) R).toSubmodule := by
    ext X
    rw [Submodule.mem_map_equiv, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule,
      mem_so, mem_so']
    have he : e.symm X = indefiniteDiagonal p q R * X := rfl
    have h1 : (indefiniteDiagonal p q R * X)ᵀ * indefiniteDiagonal p q R = Xᵀ := by
      rw [transpose_mul, transpose_indefiniteDiagonal, Matrix.mul_assoc, hη, Matrix.mul_one]
    have h2 : indefiniteDiagonal p q R * (indefiniteDiagonal p q R * X) = X := by
      rw [← Matrix.mul_assoc, hη, Matrix.one_mul]
    rw [he, h1, h2]
  have := (e.ofSubmodules _ _ hmap).finrank_eq
  rw [show finrank R (so' p q R) = finrank R (so' p q R).toSubmodule from rfl, this,
    show finrank R (so (p ⊕ q) R).toSubmodule = finrank R (so (p ⊕ q) R) from rfl, finrank_so,
    Fintype.card_sum]

end LieAlgebra.Orthogonal
