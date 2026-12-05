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

A matrix order specifies which matrices of each size are positive. Applying a completely
positive linear map to each entry of a positive matrix gives a positive matrix in its codomain.

## ii. Key results

- `LinearMap.IsCompletelyPositiveFor` : complete positivity for specified matrix cones.
- `LinearMap.IsCompletelyPositiveFor.comp` : composition preserves complete positivity.

## iii. Table of contents

- A. Complete positivity

## iv. References

-/

@[expose] public section

/-! ## A. Complete positivity -/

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
