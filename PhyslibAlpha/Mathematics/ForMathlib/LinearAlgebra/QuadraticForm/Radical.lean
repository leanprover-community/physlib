/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Nondegenerate weighted sums of squares

Over a field of characteristic not `2`, the radical of `∑ wᵢ xᵢ²` is spanned by the coordinate
vectors of zero weight (`QuadraticForm.radical_weightedSumSquares`), so the form is nondegenerate
exactly when no weight vanishes; since `2` is invertible, the same holds for its associated
bilinear form.

## i. Overview

For example `-x₀² + x₁² + x₂²` is nondegenerate, and its level set `{Q = 1}` is a
one-sheeted hyperboloid.

## ii. Key results

* `QuadraticForm.nondegenerate_weightedSumSquares_iff`: `∑ wᵢ xᵢ²` is nondegenerate iff every
  `wᵢ ≠ 0`.
* `QuadraticForm.nondegenerate_associated_weightedSumSquares_iff`: the same for its associated
  bilinear form.

## iii. Table of contents

- A. Nondegenerate weighted sums of squares

## iv. References

* `Mathlib.LinearAlgebra.QuadraticForm.Radical`
-/

/-!
## A. Nondegenerate weighted sums of squares
-/

public section

open QuadraticMap

namespace QuadraticForm

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] {w : ι → 𝕜}

/-- A weighted sum of squares is nondegenerate iff no weight vanishes: its radical is spanned
by the coordinate vectors of zero weight (`radical_weightedSumSquares`). -/
lemma nondegenerate_weightedSumSquares_iff [NeZero (2 : 𝕜)] :
    (weightedSumSquares 𝕜 w).Nondegenerate ↔ ∀ i, w i ≠ 0 := by
  have : Invertible (2 : 𝕜) := invertibleOfNonzero (NeZero.ne _)
  rw [nondegenerate_iff_radical_eq_bot, radical_weightedSumSquares]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hmem : Pi.basisFun 𝕜 ι i ∈ Pi.spanSubset 𝕜 {i | w i = 0} :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact (Pi.basisFun 𝕜 ι).ne_zero i hmem
  · rw [show {i | w i = 0} = ∅ from Set.eq_empty_of_forall_notMem h]
    simp [Pi.spanSubset]

/-- The polar form of a weighted sum of squares is nondegenerate iff no weight vanishes
(`QuadraticForm.nondegenerate_weightedSumSquares_iff` through
`QuadraticMap.nondegenerate_associated_iff`). -/
lemma nondegenerate_associated_weightedSumSquares_iff [Invertible (2 : 𝕜)] :
    (associated (weightedSumSquares 𝕜 w)).Nondegenerate ↔ ∀ i, w i ≠ 0 := by
  have : NeZero (2 : 𝕜) := ⟨Invertible.ne_zero 2⟩
  rw [nondegenerate_associated_iff, nondegenerate_weightedSumSquares_iff]

end QuadraticForm
