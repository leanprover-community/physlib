/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Complete positivity for matrix orders

Linear maps that preserve specified positive cones at every matrix size.

## i. Overview

Applying a completely positive linear map entrywise preserves positive matrices.

## ii. Key results

- `LinearMap.IsCompletelyPositiveFor` : complete positivity of a linear map.
- `LinearMap.IsCompletelyPositiveFor.comp` : composition preserves complete positivity.

## iii. Table of contents

- A. Complete positivity

## iv. References

-/

@[expose] public section

variable {R A B C : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]
  {P : (k : ℕ) → Set (Matrix (Fin k) (Fin k) A)}
  {Q : (k : ℕ) → Set (Matrix (Fin k) (Fin k) B)}
  {S : (k : ℕ) → Set (Matrix (Fin k) (Fin k) C)}

/-! ## A. Complete positivity -/

/-- A linear map is completely positive if its entrywise action preserves positive matrices. -/
def LinearMap.IsCompletelyPositiveFor (f : A →ₗ[R] B)
    (P : (k : ℕ) → Set (Matrix (Fin k) (Fin k) A))
    (Q : (k : ℕ) → Set (Matrix (Fin k) (Fin k) B)) : Prop :=
  ∀ k (M : Matrix (Fin k) (Fin k) A), M ∈ P k → M.map f ∈ Q k

/-- The composite of two completely positive maps is completely positive. -/
lemma LinearMap.IsCompletelyPositiveFor.comp {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : g.IsCompletelyPositiveFor Q S) (hf : f.IsCompletelyPositiveFor P Q) :
    (g.comp f).IsCompletelyPositiveFor P S :=
  fun k M hM ↦ hg k _ (hf k M hM)
