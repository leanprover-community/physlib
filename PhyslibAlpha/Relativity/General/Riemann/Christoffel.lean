/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Mathematics.Calculus.CoordDeriv
public import PhyslibAlpha.Relativity.General.Riemann.CoordinateMetric
import Mathlib.Tactic.Ring

/-!

# Coordinate Christoffel symbols

Levi-Civita Christoffel symbols of a coordinate metric field and their basic properties.

## i. Overview

For a `CoordinateMetric n`, the Christoffel symbols of the second kind are defined in terms of the
inverse metric components and coordinate partial derivatives by
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`.
Symmetry in the metric guarantees torsion-free symmetry `Γ^k_{ij} = Γ^k_{ji}`. Diagonal inverse
metrics collapse the contraction, and locally constant metrics have vanishing connection
coefficients.

## ii. Key results

- `CoordinateMetric.christoffel` : Levi-Civita Christoffel symbols `Γ^k_{ij}` of a coordinate
  metric.
- `CoordinateMetric.christoffel_formula` : explicit coordinate-derivative expression.
- `CoordinateMetric.christoffel_symm` : torsion-free symmetry `Γ^k_{ij} = Γ^k_{ji}`.
- `CoordinateMetric.christoffel_diag` : collapse of the contraction for diagonal inverse metrics.
- `CoordinateMetric.christoffel_congr_nhds` : local dependence on a neighborhood of the metric.
- `CoordinateMetric.christoffel_const` : vanishing symbols for a locally constant metric.

## iii. Table of contents

- A. Christoffel symbols from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.1. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  The Levi-Civita Connection. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Christoffel Connection
  (https://arxiv.org/pdf/gr-qc/9712019#page=63). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open CoordinateCurvature

namespace CoordinateMetric

/-!

## A. Christoffel symbols from a coordinate metric

At any coordinate point `x`, contracting the inverse metric `C.ginv x` against the coordinate
partial derivatives `coordDeriv` of `C.g` yields the Levi-Civita connection coefficients.

-/

/-- Levi-Civita Christoffel symbols of the second kind for a coordinate metric `C`:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, C.ginv x k l *
    (coordDeriv i (fun y => C.g y j l) x + coordDeriv j (fun y => C.g y i l) x
      - coordDeriv l (fun y => C.g y i j) x)

/-- Explicit formula for the Christoffel symbols of `C`:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
lemma christoffel_formula {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j =
      (1 / 2) * ∑ l, C.ginv x k l *
        (coordDeriv i (fun y => C.g y j l) x + coordDeriv j (fun y => C.g y i l) x
          - coordDeriv l (fun y => C.g y i j) x) :=
  rfl

/-- Symmetry of the Christoffel symbols in the lower indices (`Γ^k_{ij} = Γ^k_{ji}`), following
from metric symmetry `g_{ij} = g_{ji}`. -/
lemma christoffel_symm {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j = C.christoffel x k j i := by
  rw [christoffel_formula, christoffel_formula]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coordDeriv_congr l x (fun y => C.symm y i j)]
  ring

/-- When the inverse metric row for the upper Christoffel index is diagonal at a point, the
contraction over the summation index collapses to the diagonal term matching the upper index. -/
lemma christoffel_diag {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (k i j : Fin n) (hdiag : ∀ l : Fin n, l ≠ k → C.ginv x k l = 0) :
    C.christoffel x k i j =
      (1 / 2) * (C.ginv x k k *
        (coordDeriv i (fun y => C.g y j k) x + coordDeriv j (fun y => C.g y i k) x
          - coordDeriv k (fun y => C.g y i j) x)) := by
  rw [christoffel_formula]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]

/-- Christoffel symbols depend only on the metric values in a neighborhood of the point and the
inverse metric at that point. -/
lemma christoffel_congr_nhds {n : ℕ} {C₁ C₂ : CoordinateMetric n} (x : Fin n → ℝ)
    (k i j : Fin n) (hg : ∀ᶠ y in nhds x, C₁.g y = C₂.g y)
    (hginv : C₁.ginv x = C₂.ginv x) :
    C₁.christoffel x k i j = C₂.christoffel x k i j := by
  have hpd : ∀ (μ a b : Fin n),
      coordDeriv μ (fun y => C₁.g y a b) x = coordDeriv μ (fun y => C₂.g y a b) x :=
    fun μ a b => coordDeriv_congr_nhds μ x (hg.mono fun _ hy => congrArg (fun M => M a b) hy)
  rw [christoffel_formula, christoffel_formula, hginv]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hpd i j l, hpd j i l, hpd l i j]

/-- A locally constant metric has vanishing Christoffel symbols at that point. -/
lemma christoffel_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (k i j : Fin n) :
    C.christoffel x k i j = 0 := by
  have hpd : ∀ (μ a b : Fin n), coordDeriv μ (fun y => C.g y a b) x = 0 := by
    intro μ a b
    rw [coordDeriv_congr_nhds μ x (hg.mono fun _ hy => congrArg (fun M => M a b) hy),
      coordDeriv_const]
  rw [christoffel_formula]
  rw [Finset.sum_eq_zero (fun l _ => by rw [hpd i j l, hpd j i l, hpd l i j]; ring)]
  ring

end CoordinateMetric

end GeneralRelativity
