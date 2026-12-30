/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!

# Components along and orthogonal to a vector

Every vector of a real inner product space is the sum of a multiple of a given vector and a vector
orthogonal to it.

## i. Overview

Mathlib splits a vector into its components in a subspace and in the orthogonal complement of the
subspace. This module states the case of the line spanned by one vector without subspaces.

## ii. Key results

- `InnerProductSpace.exists_eq_smul_add` : The decomposition of a vector.
- `InnerProductSpace.norm_smul_add_sq` : The norm of a vector in terms of its components.

## iii. Table of contents

- A. The decomposition

## iv. References

* None.

-/

@[expose] public section

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-!

## A. The decomposition

-/

/-- Every vector is the sum of a multiple of `u` and a vector orthogonal to `u`. -/
lemma exists_eq_smul_add (u x : E) : ∃ (a : ℝ) (y : E), ⟪u, y⟫ = 0 ∧ x = a • u + y := by
  obtain ⟨p, hp, y, hy, h⟩ := (ℝ ∙ u).exists_add_mem_mem_orthogonal x
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hp
  exact ⟨a, y, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy, h⟩

/-- The square of the norm of a vector is the sum of the squares of the norms of its components
along `u` and orthogonal to `u`. -/
lemma norm_smul_add_sq {u y : E} (h : ⟪u, y⟫ = 0) (a : ℝ) :
    ‖a • u + y‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp

end InnerProductSpace
