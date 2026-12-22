/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!

# Differentiability of matrix determinants, adjugates, and inverses

Entrywise differentiability criteria for the determinant, adjugate, and inverse of a matrix-valued
function of real coordinates.

## i. Overview

Because the determinant and adjugate of a finite real matrix are multilinear polynomials in its
entries, entrywise differentiability of a matrix-valued map passes to its determinant, to each
adjugate entry, and—where the determinant is nonzero—to each entry of the matrix inverse
`M⁻¹ = det(M)⁻¹ • adjugate M`.

## ii. Key results

- `DifferentiableAt.matrix_det` : differentiability of `fun y => (M y).det`.
- `DifferentiableAt.matrix_adjugate` : differentiability of `fun y => (M y).adjugate a b`.
- `DifferentiableAt.matrix_inv` : differentiability of `fun y => (M y)⁻¹ a b` at nonsingular
  points.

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
cofactor adjugates, and nonsingular inverses from entrywise differentiability.

-/

/-- If every entry of a matrix-valued map is differentiable at a point, then its determinant is
differentiable at that point. -/
lemma matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

/-- If every entry of a matrix-valued map is differentiable at a point, then every entry of its
adjugate is differentiable at that point. -/
lemma matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (a b : ι) :
    DifferentiableAt ℝ (fun y => (M y).adjugate a b) x := by
  simp_rw [Matrix.adjugate_apply]
  refine matrix_det fun r c => ?_
  by_cases h : r = b
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hM r c

/-- If every entry of a matrix-valued map is differentiable at a nonsingular point, then every
entry of its matrix inverse is differentiable at that point. -/
lemma matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x)
    (hdet_ne : (M x).det ≠ 0) (a b : ι) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((matrix_det hM).inv hdet_ne).mul (matrix_adjugate hM a b)

end DifferentiableAt
