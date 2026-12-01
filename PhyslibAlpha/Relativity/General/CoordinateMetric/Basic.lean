/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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
- `CoordinateMetric.ginv_symm` : symmetry of the inverse metric on the regular domain.
- `CoordinateMetric.sum_g_mul_ginv`, `CoordinateMetric.sum_ginv_mul_g` : componentwise Kronecker
  contraction identities on the regular domain.

## iii. Table of contents

- A. Coordinate metric structure
  - A.1. Inverse metric symmetry and contraction identities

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
inverses.

-/

-- Design note: `g` and `ginv` are total maps on `ℝ^n` paired with `domain` (rather than
-- maps on a subtype, which would complicate `coordDeriv`), and `ginv` is stored explicitly
-- rather than via `Matrix.inv` so closed-form inverse metrics are used directly (unlike
-- constant background tensors such as `minkowskiMatrix`).

/-- A metric tensor field `g_{ij}(x)` and its inverse `g^{ij}(x)` on coordinate space `ℝ^n`
that are symmetric and mutual matrix inverses on a regular coordinate domain `domain`. -/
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

### A.1. Inverse metric symmetry and contraction identities

On the regular domain of a coordinate metric, left-invertibility implies right-invertibility,
symmetry of `g` implies symmetry of `ginv`, and matrix multiplication recovers the Kronecker delta
identities.

-/

/-- Construct a coordinate metric from the covariant metric, its inverse, symmetry, and the
left-to-right inverse law `g(x) g^{-1}(x) = I` on the domain; `ginv * g = I` follows by matrix
commutation of one-sided inverses. -/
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
