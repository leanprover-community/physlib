/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity
public import Physlib.Relativity.Tensors.Reindexing

/-!

# Reindexing inverse helpers for tensor permutations

Explicit evaluation lemmas for `TensorSpecies.IsReindexing.inv` on concrete index permutations.

## i. Overview

When comparing tensor identities stated in index notation `{ ... }ᵀ` against standard-basis
components, `permT_basis_repr_symm_apply` introduces `IsReindexing.inv` applied to concrete slot
permutations such as the rank-two swap and cyclic 3-index shifts. This module supplies a general
right-inverse evaluation lemma for `IsReindexing.inv` together with the cyclic 3-index shift
arising in the first Bianchi identity.

## ii. Key results

- `TensorSpecies.Tensor.IsReindexing.inv_eq_of_rightInverse` : evaluates `IsReindexing.inv` from an
  explicit right inverse.
- `TensorSpecies.Tensor.IsReindexing.inv_swap` : evaluates the inverse of the rank-two swap
  `![1, 0]` as the swap itself.
- `TensorSpecies.Tensor.IsReindexing.inv_cycle3` : evaluates the inverse of the 3-cycle
  `![0, 3, 1, 2]` as `![0, 2, 3, 1]`.

## iii. Table of contents

- A. Evaluation of reindexing inverses

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.4. [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace TensorSpecies.Tensor.IsReindexing

/-!

## A. Evaluation of reindexing inverses

Given an explicit right inverse of a finite index permutation, `IsReindexing.inv` evaluates
pointwise to that inverse.

-/

/-- Evaluate `IsReindexing.inv` from an explicit injective permutation and its right inverse. -/
lemma inv_eq_of_rightInverse {C : Type} {n : ℕ} {c₁ c₂ : Fin n → C} (f g : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b)
    (hfg : ∀ i : Fin n, f (g i) = i) {hf : IsReindexing c₁ c₂ f} (i : Fin n) :
    IsReindexing.inv f hf i = g i :=
  hinj _ _ (by rw [IsReindexing.inv_apply_apply f hf, hfg])

/-- The inverse of the rank-two swap `![1, 0]` is the swap itself. -/
lemma inv_swap {C : Type} {c₁ c₂ : Fin 2 → C} {hf : IsReindexing c₁ c₂ ![1, 0]} (i : Fin 2) :
    IsReindexing.inv ![1, 0] hf i = ![1, 0] i :=
  inv_eq_of_rightInverse ![1, 0] ![1, 0] (by decide) (by decide) i

/-- The inverse of the cyclic last-three-slot permutation `![0, 3, 1, 2]` is `![0, 2, 3, 1]`. -/
lemma inv_cycle3 {C : Type} {c₁ c₂ : Fin 4 → C} {hf : IsReindexing c₁ c₂ ![0, 3, 1, 2]}
    (i : Fin 4) : IsReindexing.inv ![0, 3, 1, 2] hf i = ![0, 2, 3, 1] i :=
  inv_eq_of_rightInverse ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide) i

end TensorSpecies.Tensor.IsReindexing
