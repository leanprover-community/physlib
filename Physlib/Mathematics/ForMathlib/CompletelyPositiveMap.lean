/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Complete positivity of linear maps

The complete positivity test for a linear map between C⋆-algebras.

## i. Overview

A completely positive linear map preserves positive matrices when applied entrywise.
A proof of complete positivity bundles the linear map as a Mathlib `A →CP B`.

## ii. Key results

- `LinearMap.IsCompletelyPositive` : complete positivity of a linear map.
- `LinearMap.IsCompletelyPositive.toCompletelyPositiveMap` : bundle a completely positive map.
- `LinearMap.IsCompletelyPositive.comp` : complete positivity is preserved by composition.

## iii. Table of contents

- A. Complete positivity

## iv. References

-/

@[expose] public section

open scoped CStarAlgebra

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-! ## A. Complete positivity -/

/-- A linear map is completely positive if its entrywise action preserves positive matrices. -/
def LinearMap.IsCompletelyPositive (f : A →ₗ[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map f

/-- Bundle a completely positive linear map as a Mathlib completely positive map. -/
def LinearMap.IsCompletelyPositive.toCompletelyPositiveMap {f : A →ₗ[ℂ] B}
    (hf : f.IsCompletelyPositive) : A →CP B :=
  ⟨f, hf⟩

/-- The composite of two completely positive maps is completely positive. -/
lemma LinearMap.IsCompletelyPositive.comp {g : B →ₗ[ℂ] C} {f : A →ₗ[ℂ] B}
    (hg : g.IsCompletelyPositive) (hf : f.IsCompletelyPositive) : (g.comp f).IsCompletelyPositive :=
  fun k M hM ↦ hg k _ (hf k M hM)
