/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!

# Differentiability of matrix determinants, adjugates, and inverses

Entrywise differentiability criteria for the determinant, adjugate, and inverse of a matrix-valued
function over a nontrivially normed field.

## i. Overview

The determinant and each adjugate entry of a finite matrix are multilinear polynomials in its
entries. Entrywise differentiability of a matrix-valued map therefore passes to its determinant, to
each adjugate entry, and—where the determinant is nonzero—to each entry of its inverse, since the
inverse is the adjugate divided by the determinant.

## ii. Key results

- `DifferentiableAt.matrix_det` : the determinant of an entrywise differentiable matrix-valued map
  is differentiable.
- `DifferentiableAt.matrix_adjugate_apply` : every entry of the adjugate of an entrywise
  differentiable matrix-valued map is differentiable.
- `DifferentiableAt.matrix_inv_apply` : every entry of the inverse of an entrywise differentiable
  matrix-valued map is differentiable where the matrix is invertible.

## iii. Table of contents

- A. Matrix determinant, adjugate, and inverse differentiability

## iv. References

* J. R. Magnus and H. Neudecker, *Matrix Differential Calculus with Applications in Statistics
  and Econometrics* (3rd ed., 2019), Ch. 8, Sec. 8.3–8.4. [ref: magnus_neudecker_2019]
* K. B. Petersen and M. S. Pedersen, *The Matrix Cookbook* (2012), Sec. 2.1–2.2, Derivatives of
  Determinants and Inverses (https://www.math.uwaterloo.ca/~hwolkowi/matrixcookbook.pdf#page=8).
  [ref: petersen_pedersen_2012]
-/

@[expose] public section

namespace DifferentiableAt

/-!

## A. Matrix determinant, adjugate, and inverse differentiability

Expansion of determinants in terms of permutations yields differentiability of determinants,
adjugates, and inverses from entrywise differentiability.

-/

/-- If every entry of a matrix-valued map is differentiable at a point, then its determinant is
differentiable at that point. -/
lemma matrix_det {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι 𝕜} {x : E}
    (hM : ∀ a b, DifferentiableAt 𝕜 (fun y => M y a b) x) :
    DifferentiableAt 𝕜 (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

/-- If every entry of a matrix-valued map is differentiable at a point, then every entry of its
adjugate is differentiable at that point. -/
lemma matrix_adjugate_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι 𝕜} {x : E}
    (hM : ∀ a b, DifferentiableAt 𝕜 (fun y => M y a b) x) (a b : ι) :
    DifferentiableAt 𝕜 (fun y => (M y).adjugate a b) x := by
  simp_rw [Matrix.adjugate_apply]
  refine matrix_det fun r c => ?_
  by_cases h : r = b
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hM r c

/-- If every entry of a matrix-valued map is differentiable at a point where the matrix is
invertible, then every entry of its inverse is differentiable at that point. -/
lemma matrix_inv_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι 𝕜} {x : E}
    (hM : ∀ a b, DifferentiableAt 𝕜 (fun y => M y a b) x)
    (hdet_ne : (M x).det ≠ 0) (a b : ι) :
    DifferentiableAt 𝕜 (fun y => (M y)⁻¹ a b) x := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((matrix_det hM).inv hdet_ne).mul (matrix_adjugate_apply hM a b)

end DifferentiableAt
