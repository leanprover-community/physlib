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

Linear maps between C⋆-algebras that keep positive matrices positive.

## i. Overview

Mathlib bundles completely positive maps as `A →CP B`. A map is completely positive when it is
such a bundled map. Linear maps, continuous linear maps and the extensions of channels are then
completely positive through their underlying functions.

Unital completely positive maps satisfy the Kadison–Schwarz inequality `f a⋆ f a ≤ f (a⋆ a)`.
A positive map is multiplicative if equality holds for every `a`.

## ii. Key results

- `IsCompletelyPositiveMap` : a map is completely positive.
- `CompletelyPositiveMapClass.isCompletelyPositiveMap` : star homomorphisms and completely
  positive maps are completely positive.
- `IsCompletelyPositiveMap.comp` : composites of completely positive maps are completely positive.
- `CompletelyPositiveMap.star_apply_mul_apply_le` : the Kadison–Schwarz inequality.
- `PositiveLinearMap.apply_mul_of_apply_star_mul_self` : multiplicativity from equality.

## iii. Table of contents

- A. Completely positive maps
- B. Diagonal entries of positive matrices
- C. The Kadison–Schwarz inequality
- D. Multiplicativity

## iv. References

* None.

-/

@[expose] public section

open scoped CStarAlgebra

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {n : Type*} [Fintype n]

/-! ## A. Completely positive maps -/

/-- A map between C⋆-algebras is completely positive when it is a completely positive map
`A →CP B`. -/
def IsCompletelyPositiveMap (f : A → B) : Prop := ∃ g : A →CP B, ⇑g = f

/-- Star homomorphisms and completely positive maps are completely positive. -/
lemma CompletelyPositiveMapClass.isCompletelyPositiveMap {F : Type*} [FunLike F A B]
    [LinearMapClass F ℂ A B] [CompletelyPositiveMapClass F A B] (f : F) :
    IsCompletelyPositiveMap f :=
  ⟨f, rfl⟩

/-- The composite of two completely positive maps. -/
noncomputable def CompletelyPositiveMap.comp (g : B →CP C) (f : A →CP B) : A →CP C where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_cstarMatrix_nonneg' k M hM :=
    g.map_cstarMatrix_nonneg' k _ (f.map_cstarMatrix_nonneg' k M hM)

/-- The composite of two completely positive maps is completely positive. -/
lemma IsCompletelyPositiveMap.comp {g : B → C} {f : A → B} (hg : IsCompletelyPositiveMap g)
    (hf : IsCompletelyPositiveMap f) : IsCompletelyPositiveMap (g ∘ f) := by
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨f, rfl⟩ := hf
  exact ⟨g.comp f, rfl⟩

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
