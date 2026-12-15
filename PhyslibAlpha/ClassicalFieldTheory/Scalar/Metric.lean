/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-!
# Metric convention for the real scalar field

Make the timelike sign explicit where the inverse metric is contracted.

## i. Overview

The covariant and inverse matrices are components at one chart point. The
identity under simultaneous sign reversal is algebraic in these two arguments.
The geometric adapter supplies matrices from an actual coordinate metric.

## ii. Key results

- `flip_density` proves invariance in arbitrary dimension.
- `flat_density` evaluates the density in conformally flat coordinates.

## iii. Table of contents

- A. Sign reversal
- B. Spatially flat conformal chart

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=10),
  Sec. 2. [ref: chen2017]
-/

open Matrix
@[expose] public noncomputable section
namespace ClassicalFieldTheory.Scalar

/-!
## A. Sign reversal
-/

/-- Timelike sign, restricted to +1 or −1. -/
abbrev Signature := {s : ℝ // s ^ 2 = 1}

/-- The mostly negative convention used in Physlib's Minkowski metric. -/
def mostlyMinus : Signature := ⟨1, one_pow _⟩

/-- The mostly positive convention. -/
def mostlyPlus : Signature := ⟨-1, by norm_num⟩

/-- Reverse the timelike sign. -/
def flip (s : Signature) : Signature := ⟨-s.val, by rw [neg_sq, s.property]⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Scalar density for a covector p and potential energy V. -/
def density (s : Signature) (g gi : Matrix ι ι ℝ) (p : ι → ℝ) (V : ℝ) :=
  Real.sqrt |g.det| * (s.val / 2 * (∑ i, ∑ j, gi i j * p i * p j) - V)

lemma flip_density (s : Signature) (g gi : Matrix ι ι ℝ) (p : ι → ℝ) (V : ℝ) :
    density (flip s) (-g) (-gi) p V = density s g gi p V := by
  simp [density, flip, det_neg, abs_mul, abs_pow, neg_div, neg_mul, Finset.sum_neg_distrib]

/-!
## B. Spatially flat conformal chart
-/

/-- Time followed by the three spatial coordinates. -/
abbrev Index := Fin 1 ⊕ Fin 3

/-- Conformal metric in the selected signature. -/
def flat (s : Signature) (a : ℝ) : Matrix Index Index ℝ :=
  diagonal (Sum.elim (fun _ => s.val * a^2) (fun _ => -(s.val * a^2)))

lemma inverse (s : Signature) {a : ℝ} (ha : a ≠ 0) : flat s a * flat s a⁻¹ = 1 := by
  rw [flat, flat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, neg_mul_neg] <;>
    rw [mul_mul_mul_comm, ← sq, s.property, ← mul_pow, mul_inv_cancel₀ ha] <;> simp

lemma volume (s : Signature) (a : ℝ) : Real.sqrt |(flat s a).det| = a^4 := by
  rw [flat, det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (s.val*a^2)^1 * (-(s.val*a^2))^3 = -(s.val^2)^2 * (a^4)^2 by ring,
    s.property]
  simp [(show Even 4 from ⟨2, rfl⟩).pow_abs]
  exact Real.sqrt_sq (by positivity)

lemma flat_density (s : Signature) {a : ℝ} (ha : a ≠ 0) (p : Index → ℝ) (V : ℝ) :
    density s (flat s a) (flat s a⁻¹) p V =
      a^2/2 * ((p (.inl 0))^2 - ∑ i, (p (.inr i))^2) - a^4 * V := by
  rw [density, volume]
  have h : (∑ i, ∑ j, flat s a⁻¹ i j * p i * p j) =
      s.val * a⁻¹^2 * ((p (.inl 0))^2 - ∑ i, (p (.inr i))^2) := by
    simp [flat, diagonal_apply, Fintype.sum_sum_type, ite_mul, Finset.mul_sum,
      mul_add, mul_neg, pow_two, mul_assoc, neg_mul, sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [h, ← mul_assoc (s.val / 2), div_mul_eq_mul_div, ← mul_assoc, ← sq, s.property]
  field_simp

end ClassicalFieldTheory.Scalar
