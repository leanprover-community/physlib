/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# Completely positive maps

Linear maps that preserve positivity at every matrix size.

## i. Overview

Complete positivity means preserving the specified positive cones at every matrix size.
For C⋆-algebras these cones come from the order on `CStarMatrix`. A completely positive
linear map between C⋆-algebras can be bundled as a Mathlib `A →CP B`.

Unital completely positive maps satisfy the Kadison–Schwarz inequality `f a⋆ f a ≤ f (a⋆ a)`.
A positive map is multiplicative if equality holds for every `a`.

## ii. Key results

- `LinearMap.IsCompletelyPositiveFor` : complete positivity for specified matrix cones.
- `LinearMap.IsCompletelyPositive` : complete positivity for the C⋆-algebra matrix order.
- `LinearMap.IsCompletelyPositive.toCompletelyPositiveMap` : bundle a completely positive linear
  map as a Mathlib completely positive map.
- `CompletelyPositiveMap.star_apply_mul_apply_le` : the Kadison–Schwarz inequality.
- `PositiveLinearMap.apply_mul_of_apply_star_mul_self` : multiplicativity from equality.

## iii. Table of contents

- A. Completely positive maps
- B. Diagonal entries of positive matrices
- C. The Kadison–Schwarz inequality
- D. Multiplicativity

## iv. References

-/

@[expose] public section

open scoped CStarAlgebra

/-! ## A. Completely positive maps -/

namespace LinearMap

variable {R A B C : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
  {P : (k : ℕ) → Set (Matrix (Fin k) (Fin k) A)}
  {Q : (k : ℕ) → Set (Matrix (Fin k) (Fin k) B)}
  {S : (k : ℕ) → Set (Matrix (Fin k) (Fin k) C)}

/-- Complete positivity of a linear map for the specified positive cones at each matrix size. -/
def IsCompletelyPositiveFor (f : A →ₗ[R] B)
    (P : (k : ℕ) → Set (Matrix (Fin k) (Fin k) A))
    (Q : (k : ℕ) → Set (Matrix (Fin k) (Fin k) B)) : Prop :=
  ∀ k (M : Matrix (Fin k) (Fin k) A), M ∈ P k → M.map f ∈ Q k

/-- Composition preserves complete positivity for the specified matrix cones. -/
lemma IsCompletelyPositiveFor.comp {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : g.IsCompletelyPositiveFor Q S) (hf : f.IsCompletelyPositiveFor P Q) :
    (g.comp f).IsCompletelyPositiveFor P S :=
  fun k M hM ↦ hg k _ (hf k M hM)

end LinearMap

section CompletelyPositive

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Complete positivity for the canonical matrix order of C⋆-algebras. -/
abbrev LinearMap.IsCompletelyPositive (f : A →ₗ[ℂ] B) : Prop :=
  f.IsCompletelyPositiveFor
    (fun _ ↦ {M | 0 ≤ CStarMatrix.ofMatrix M})
    (fun _ ↦ {M | 0 ≤ CStarMatrix.ofMatrix M})

/-- Bundle a completely positive linear map as a Mathlib completely positive map. -/
def LinearMap.IsCompletelyPositive.toCompletelyPositiveMap {f : A →ₗ[ℂ] B}
    (hf : f.IsCompletelyPositive) : A →CP B where
  toLinearMap := f
  map_cstarMatrix_nonneg' := hf

/-- The underlying linear map of a completely positive map is completely positive. -/
lemma CompletelyPositiveMap.isCompletelyPositive (f : A →CP B) :
    f.toLinearMap.IsCompletelyPositive :=
  f.map_cstarMatrix_nonneg'

end CompletelyPositive

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {n : Type*} [Fintype n]

/-! ## B. Diagonal entries of positive matrices -/

/-- The diagonal entries of a positive matrix over a C⋆-algebra are positive. -/
lemma CStarMatrix.nonneg_apply_self {M : CStarMatrix n n B} (hM : 0 ≤ M) (i : n) :
    0 ≤ M i i := by
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨N, rfl⟩ := hM
    exact Finset.sum_nonneg fun j _ ↦ star_mul_self_nonneg (N j i)
  | zero => exact le_rfl
  | add M N _ _ hM hN => exact add_nonneg hM hN

/-! ## C. The Kadison–Schwarz inequality -/

/-- The Kadison–Schwarz inequality `f a⋆ f a ≤ f (a⋆ a)` for a unital completely positive map. -/
lemma CompletelyPositiveMap.star_apply_mul_apply_le (f : A →CP B) (hf : f 1 = 1) (a : A) :
    star (f a) * f a ≤ f (star a * a) := by
  have h := CStarMatrix.nonneg_apply_self (star_left_conjugate_nonneg
    (f.map_cstarMatrix_nonneg _ (star_mul_self_nonneg
      (CStarMatrix.ofMatrix !![a, 1; 0, 0] : CStarMatrix (Fin 2) (Fin 2) A)))
    (CStarMatrix.ofMatrix !![1, 0; -f a, 0])) 0
  simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply, Fin.sum_univ_two,
    hf, map_star] using h

/-! ## D. Multiplicativity -/

/-- A positive linear map with `f (a⋆ a) = f a⋆ f a` for every `a` is multiplicative. -/
lemma PositiveLinearMap.apply_mul_of_apply_star_mul_self (f : A →ₚ[ℂ] B)
    (h : ∀ a, f (star a * a) = star (f a) * f a) (a b : A) : f (a * b) = f a * f b := by
  have hab := h (star a + b)
  have hia := h (star a + Complex.I • b)
  have ha : f (a * star a) = f a * star (f a) := by simpa [map_star] using h (star a)
  simp only [star_add, star_smul, star_star, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, map_star, Complex.star_def, Complex.conj_I, h, ha] at hab hia
  linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq]))
    (1 / 2 : ℂ) • hab - (Complex.I / 2) • hia
