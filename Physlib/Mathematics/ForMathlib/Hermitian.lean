/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Eigenvalue bounds for Hermitian matrices

The matrix order bounds the eigenvalues of a Hermitian matrix.

## i. Overview

If a Hermitian matrix `K` lies between `-1` and `1`, so do its eigenvalues.

## ii. Key results

- `Matrix.IsHermitian.abs_eigenvalues_le_one` : the eigenvalues have absolute value at most one.

## iii. Table of contents

- A. Eigenvalues of a matrix between `-1` and `1`

## iv. References

-/

@[expose] public section

namespace Matrix.IsHermitian

open scoped ComplexOrder MatrixOrder

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ## A. Eigenvalues of a matrix between `-1` and `1` -/

/-- The eigenvalues of a Hermitian `K` with `-1 ≤ K ≤ 1` lie in `[-1, 1]`. -/
lemma abs_eigenvalues_le_one {K : Matrix n n 𝕜} (hK : K.IsHermitian)
    (h₁ : -1 ≤ K) (h₂ : K ≤ 1) (i : n) : |hK.eigenvalues i| ≤ 1 := by
  have hi := hK.eigenvalues_mem_spectrum_real i
  refine abs_le.mpr ⟨?_, (CFC.le_one_iff (R := ℝ) K hK.isSelfAdjoint).mp h₂ _ hi⟩
  exact (algebraMap_le_iff_le_spectrum (r := (-1 : ℝ)) hK.isSelfAdjoint).mp
    (by simpa only [map_neg, map_one] using h₁) _ hi

end Matrix.IsHermitian
