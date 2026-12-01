/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!

# Coordinate metric fields

Coordinate-chart metric fields paired with their inverse components and regular coordinate domain.

## i. Overview

A `CoordinateMetric n` packages a symmetric coordinate-dependent metric matrix field `g_{ij}(x)`,
an inverse metric matrix field `g^{ij}(x)`, and the regular chart domain on which the two are
two-sided matrix inverses. Keeping `symm`, `inv_left`, and `inv_right` inside the structure
avoids passing unbundled matrix fields and metric assumptions across Christoffel and curvature
definitions.

## ii. Key results

- `CoordinateMetric` : symmetric coordinate metric field paired with its inverse and domain.

## iii. Table of contents

- A. Coordinate metric structure

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.1. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.4 &
  Ch. 13, Sec. 13.1. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Metric Tensors. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Metric
  (https://arxiv.org/pdf/gr-qc/9712019#page=58). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. Coordinate metric structure

A coordinate metric field specifies symmetric covariant metric components `g_{ij}(x)` at every
coordinate point and contravariant inverse components `g^{ij}(x)` inverse to `g` on `domain`.

-/

/-- A coordinate-chart metric field `g` paired with its inverse `ginv` and regularity domain. -/
structure CoordinateMetric (n : ℕ) where
  /-- Covariant metric components `g_{ij}(x)` in coordinates `x`. -/
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Contravariant inverse metric components `g^{ij}(x)` in coordinates `x`. -/
  ginv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Coordinate domain where `g` is nondegenerate and invertible by `ginv`. -/
  domain : Set (Fin n → ℝ)
  /-- Symmetry of the covariant metric components: `g_{ij}(x) = g_{ji}(x)`. -/
  symm : ∀ x i j, g x i j = g x j i
  /-- Left-to-right matrix inverse relation `g(x) g^{-1}(x) = I` on `domain`. -/
  inv_left : ∀ x ∈ domain, g x * ginv x = 1
  /-- Right-to-left matrix inverse relation `g^{-1}(x) g(x) = I` on `domain`. -/
  inv_right : ∀ x ∈ domain, ginv x * g x = 1

end GeneralRelativity
