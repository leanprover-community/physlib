/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Complex.Basic

/-!
# Linear canonical frames

Relate column and row normalizations of a finite symplectic frame.

## i. Overview

A square complex frame with symplectic multiplier i has the same multiplier
when transposed. The column pairing is convenient for differential equations.
The row pairing gives equal-time commutators.

## ii. Key results

- `J` orders the position coordinates before the momenta, with a positive upper-right block.
- `transpose_iff` interchanges the two normalizations.

## iii. Table of contents

- A. Transposition of a frame

## iv. References

- Mathlib, `Matrix.fromBlocks_multiply`.
-/

open Complex Matrix
@[expose] public noncomputable section
namespace LinearHamiltonianSystem

/-!
## A. Transposition of a frame
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Standard symplectic form with position before momentum. -/
def J (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 0 1 (-1) 0

omit [Fintype ι] in
/-- Mathlib uses the opposite sign for the standard symplectic form. -/
lemma J_eq_neg : J ι = -Matrix.J ι ℂ := by
  rw [J, Matrix.J, fromBlocks_neg, neg_neg, neg_zero]

lemma square : J ι * J ι = -1 := by
  rw [J_eq_neg, neg_mul_neg, Matrix.J_squared]

lemma transpose_frame (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (h : Mᵀ * J ι * M = I • J ι) : M * J ι * Mᵀ = I • J ι := by
  have hinv : (I • (J ι * Mᵀ * J ι)) * M = 1 := by
    rw [smul_mul_assoc, mul_assoc (J ι) Mᵀ, mul_assoc (J ι), h,
      mul_smul_comm, square, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have e := congrArg (fun A => A * J ι) (mul_eq_one_comm.mp hinv)
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, square, mul_neg, mul_one, one_mul] at e
  have he := congrArg (fun A => I • A) e
  simpa [smul_smul, I_mul_I, mul_assoc] using he

lemma transpose_iff (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    Mᵀ * J ι * M = I • J ι ↔ M * J ι * Mᵀ = I • J ι := by
  exact ⟨transpose_frame M, fun h => by simpa using transpose_frame Mᵀ (by simpa using h)⟩

end LinearHamiltonianSystem
