/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Physlib.Relativity.MinkowskiMatrix

/-!

# Coordinate metric fields

Coordinate-chart metric fields paired with their inverse components and regular coordinate domain.

## i. Overview

A coordinate metric in `n` dimensions assigns a symmetric covariant metric matrix `g_{ij}(x)` at
each coordinate point, together with contravariant inverse components `g^{ij}(x)` on the regular
coordinate domain where the two matrices are two-sided inverses. On that domain, symmetry of the
covariant metric forces symmetry of the inverse metric `g^{ij} = g^{ji}` and supplies the
contraction identities `g_{ik} g^{kj} = δ_i^j` and `g^{ik} g_{kj} = δ^i_j`.

## ii. Key results

- `CoordinateMetric` : symmetric coordinate metric field paired with its inverse and domain.
- `CoordinateMetric.ofInvLeft` : constructor deriving the right-inverse law from the left.
- `CoordinateMetric.const`, `CoordinateMetric.minkowski` : constant symmetric metric and
  `(d + 1)`-dimensional Minkowski spacetime metric constructors.
- `CoordinateMetric.ginv_symm` : symmetry of the inverse metric on the regular domain.
- `CoordinateMetric.sum_g_mul_ginv`, `CoordinateMetric.sum_ginv_mul_g` : componentwise Kronecker
  contraction identities on the regular domain.

## iii. Table of contents

- A. Coordinate metric structure
  - A.1. Constructors and Minkowski specialization
  - A.2. Inverse metric symmetry and contraction identities

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.3. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.4 &
  Ch. 13, Sec. 13.1. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Metric Tensors. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, The Metric Again
  (https://arxiv.org/pdf/gr-qc/9712019#page=48). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. Coordinate metric structure

A coordinate metric carries covariant components `g_{ij}(x)`, contravariant inverse components
`g^{ij}(x)`, symmetry of `g`, and the regular chart domain where `g` and `ginv` are mutual matrix
inverses. Defining `g` and `ginv` as total functions on coordinate space `ℝ^n` paired with the
regular domain avoids restricting partial derivatives to domain subtypes, while carrying `ginv`
explicitly allows closed-form inverse metrics (such as diagonal or constant metrics) to be used
directly without inverting matrices entrywise.

-/

/-- A metric tensor field `g_{ij}(x)` and its inverse `g^{ij}(x)` on coordinate space `ℝ^n`
that are symmetric and mutual matrix inverses on its regular coordinate `domain`. -/
structure CoordinateMetric (n : ℕ) where
  /-- Covariant metric components `g_{ij}` at a coordinate point. -/
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Contravariant inverse metric components `g^{ij}` at a coordinate point. -/
  ginv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Coordinate domain where the metric is nondegenerate and invertible. -/
  domain : Set (Fin n → ℝ)
  /-- Symmetry of the covariant metric components: `g_{ij} = g_{ji}` at every point. -/
  symm : ∀ x i j, g x i j = g x j i
  /-- Left-to-right matrix inverse relation `g(x) g^{-1}(x) = I` on `domain`. -/
  inv_left : ∀ x ∈ domain, g x * ginv x = 1
  /-- Right-to-left matrix inverse relation `g^{-1}(x) g(x) = I` on `domain`. -/
  inv_right : ∀ x ∈ domain, ginv x * g x = 1

namespace CoordinateMetric

/-!

### A.1. Constructors and Minkowski specialization

A coordinate metric may be built from a single left-inverse identity `g(x) g^{-1}(x) = I`, from a
constant symmetric invertible matrix everywhere on coordinate space, or specialized directly to
the `(d + 1)`-dimensional Minkowski spacetime metric `η`.

-/

/-- Construct a coordinate metric from the covariant metric, its inverse, symmetry, and the
left-to-right inverse law `g(x) g^{-1}(x) = I` on the domain, which also determines
`g^{-1}(x) g(x) = I`. -/
def ofInvLeft {n : ℕ}
    (g ginv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (domain : Set (Fin n → ℝ))
    (symm : ∀ x i j, g x i j = g x j i)
    (inv_left : ∀ x ∈ domain, g x * ginv x = 1) : CoordinateMetric n where
  g := g
  ginv := ginv
  domain := domain
  symm := symm
  inv_left := inv_left
  inv_right := fun x hx => mul_eq_one_comm.2 (inv_left x hx)

/-- Constant symmetric invertible metric field defined everywhere on `n`-dimensional coordinate
space. -/
def const {n : ℕ} (G Ginv : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, G i j = G j i) (hinv : G * Ginv = 1) : CoordinateMetric n :=
  ofInvLeft (fun _ => G) (fun _ => Ginv) Set.univ (fun _ => hsymm) (fun _ _ => hinv)

/-- The `(d + 1)`-dimensional flat Minkowski spacetime coordinate metric `η = diag(1, -1, ..., -1)`
with global regular domain `Set.univ`. -/
def minkowski (d : ℕ) : CoordinateMetric (d + 1) :=
  let e : Fin (d + 1) ≃ Fin 1 ⊕ Fin d :=
    (finCongr (Nat.add_comm d 1)).trans finSumFinEquiv.symm
  let η : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := minkowskiMatrix.submatrix e e
  const η η
    (fun i j => by
      change minkowskiMatrix (e i) (e j) = minkowskiMatrix (e j) (e i)
      rw [← Matrix.transpose_apply minkowskiMatrix (e j) (e i), minkowskiMatrix.eq_transpose])
    (by
      change minkowskiMatrix.submatrix e e * minkowskiMatrix.submatrix e e = 1
      rw [Matrix.submatrix_mul_equiv, minkowskiMatrix.sq, Matrix.submatrix_one_equiv])

/-!

### A.2. Inverse metric symmetry and contraction identities

On the regular domain of a coordinate metric, symmetry of `g` implies symmetry of `ginv`, and
matrix multiplication recovers the Kronecker delta identities.

-/

/-- On the regular domain of a symmetric coordinate metric, the inverse metric is also symmetric:
`g^{ij}(x) = g^{ji}(x)`. -/
lemma ginv_symm {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ} (hx : x ∈ C.domain)
    (i j : Fin n) : C.ginv x i j = C.ginv x j i := by
  have ht : Matrix.transpose (C.g x) = C.g x := by
    ext a b
    exact C.symm x b a
  have htrans : Matrix.transpose (C.ginv x) * C.g x = 1 := by
    have h := congrArg Matrix.transpose (C.inv_left x hx)
    rwa [Matrix.transpose_mul, Matrix.transpose_one, ht] at h
  have hsq : Matrix.transpose (C.ginv x) = C.ginv x := by
    calc Matrix.transpose (C.ginv x)
        = Matrix.transpose (C.ginv x) * (C.g x * C.ginv x) := by
          rw [C.inv_left x hx, Matrix.mul_one]
      _ = (Matrix.transpose (C.ginv x) * C.g x) * C.ginv x := by rw [Matrix.mul_assoc]
      _ = C.ginv x := by rw [htrans, Matrix.one_mul]
  exact congrFun (congrFun hsq j) i

/-- Componentwise metric-inverse contraction on the regular domain:
`∑ k, g_{ik} g^{kj} = δ_i^j`. -/
lemma sum_g_mul_ginv {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ} (hx : x ∈ C.domain)
    (i j : Fin n) :
    (∑ k : Fin n, C.g x i k * C.ginv x k j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (C.inv_left x hx) i) j

/-- Componentwise inverse-metric contraction on the regular domain:
`∑ k, g^{ik} g_{kj} = δ^i_j`. -/
lemma sum_ginv_mul_g {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ} (hx : x ∈ C.domain)
    (i j : Fin n) :
    (∑ k : Fin n, C.ginv x i k * C.g x k j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (C.inv_right x hx) i) j

end CoordinateMetric

end GeneralRelativity
