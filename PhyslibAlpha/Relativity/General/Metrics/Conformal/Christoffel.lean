/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Conformal.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import Mathlib.Tactic.FieldSimp

/-!

# Christoffel symbols of a conformally rescaled metric

The Levi-Civita connection of `g̃ = f g` in terms of the connection of `g` and the derivatives of
the conformal factor

## i. Overview

The Levi-Civita connection is not a conformal invariant: rescaling `g̃ = f g` changes the
Christoffel symbols by terms built from `∂_μ f / f`. Differentiating the rescaled components
`g̃_{μν} = f g_{μν}` with the Leibniz rule splits the Christoffel symbols of `g̃` into those of `g`
plus a correction in which the conformal factor appears exactly once, and in which the inverse
metric contracts the derivatives of that factor. For `f = φ²` this is the classical conformal
connection formula `Γ̃^k_{ij} = Γ^k_{ij} + δ^k_i ∂_j φ / φ + δ^k_j ∂_i φ / φ - g_{ij} g^{kl}
∂_l φ / φ` of a conformally flat metric, the connection used in Nordström's theory.

## ii. Key results

- `christoffel_conformal` : the Christoffel symbols of `f g` as those of `g` plus a correction
  linear in `∂_μ f / f`
- `christoffel_conformal_sq` : the classical formula
  `Γ̃^k_{ij} = Γ^k_{ij} + δ^k_i ∂_j φ / φ + δ^k_j ∂_i φ / φ - g_{ij} g^{kl} ∂_l φ / φ` for `φ² g`
- `christoffel_conformal_sq_of_const` : the same formula over a base metric constant near the point,
  where the connection of `g` drops out

## iii. Table of contents

- A. The conformal connection
  - A.1. The correction term
  - A.2. The Christoffel symbols of a conformally rescaled metric

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D, the conformal transformation of the connection
  `Γ̃^k_{ij}`. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=66). [ref: Carroll1997]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Conformal

open CoordinateMetric SpaceTime

/-!

## A. The conformal connection

Rescaling the metric by a scalar factor rescales the derivatives of its components, and the
Leibniz rule separates the contribution of the original metric from that of the factor.

-/

/-!

### A.1. The correction term

The correction to the Christoffel symbols is the inverse metric contracted against the derivatives
of the conformal factor with the indices shifted by the metric.

-/

/-- The correction to the Christoffel symbols produced by the conformal factor `f`: the inverse
metric `g^{kl}` contracted against `∂_i f g_{jl} + ∂_j f g_{il} - ∂_l f g_{ij}`, divided by `2 f`.
This is the conformal connection term of `g̃ = f g`. -/
noncomputable def conformalChristoffelCorrection {d : ℕ} (C : CoordinateMetric d)
    (f : SpaceTime d → ℝ) (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) : ℝ :=
  (1 / 2) * (f x)⁻¹ *
    ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l *
      (∂_ i f x * C.gComp x j l + ∂_ j f x * C.gComp x i l - ∂_ l f x * C.gComp x i j)

/-!

### A.2. The Christoffel symbols of a conformally rescaled metric

The connection of `f g` is the connection of `g` plus the correction, and the two terms come from
differentiating the product `f g_{μν}`.

-/

/-- Derivative of the rescaled metric components: the Leibniz rule applied to `f g_{μν}`. -/
private lemma deriv_conformal_gComp {d : ℕ} (C : CoordinateMetric d) (f : SpaceTime d → ℝ)
    (x : SpaceTime d) (hf : DifferentiableAt ℝ f x)
    (hg : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (a b c : Fin 1 ⊕ Fin d) :
    ∂_ a (fun y => (conformal C f).gComp y b c) x =
      f x * ∂_ a (fun y => C.gComp y b c) x + ∂_ a f x * C.gComp x b c := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq a
    (Filter.Eventually.of_forall fun y => conformal_gComp C f y b c),
    SpaceTime.deriv_mul_apply a hf (hg b c), add_comm]

/-- The Christoffel symbols of a conformally rescaled metric `g̃ = f g` are those of `g` plus the
conformal correction, which is linear in the derivatives of the conformal factor. -/
lemma christoffel_conformal {d : ℕ} (C : CoordinateMetric d) (f : SpaceTime d → ℝ)
    (x : SpaceTime d) (hf : f x ≠ 0) (hfD : DifferentiableAt ℝ f x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (k i j : Fin 1 ⊕ Fin d) :
    (conformal C f).christoffel x k i j =
      C.christoffel x k i j + conformalChristoffelCorrection C f x k i j := by
  have hsummand : ∀ l : Fin 1 ⊕ Fin d,
      (f x)⁻¹ * C.ginvComp x k l *
          ((f x * ∂_ i (fun y => C.gComp y j l) x + ∂_ i f x * C.gComp x j l)
            + (f x * ∂_ j (fun y => C.gComp y i l) x + ∂_ j f x * C.gComp x i l)
            - (f x * ∂_ l (fun y => C.gComp y i j) x + ∂_ l f x * C.gComp x i j)) =
        (f x)⁻¹ * f x *
            (C.ginvComp x k l * (∂_ i (fun y => C.gComp y j l) x +
              ∂_ j (fun y => C.gComp y i l) x - ∂_ l (fun y => C.gComp y i j) x))
          + (f x)⁻¹ *
            (C.ginvComp x k l * (∂_ i f x * C.gComp x j l + ∂_ j f x * C.gComp x i l
              - ∂_ l f x * C.gComp x i j)) := by
    intro l
    ring
  have hcancel : (f x)⁻¹ * f x = 1 := inv_mul_cancel₀ hf
  rw [christoffel_formula, christoffel_formula, conformalChristoffelCorrection]
  simp only [conformal_ginvComp, deriv_conformal_gComp C f x hfD hgD]
  rw [Finset.sum_congr rfl (fun l _ => hsummand l), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hcancel, one_mul]
  ring

end Metrics.Conformal

end GeneralRelativity

namespace GeneralRelativity

namespace Metrics.Conformal

open CoordinateMetric SpaceTime

/-- Contracting the inverse metric against a covariant row of the metric gives the Kronecker delta:
`∑ l, g^{μl} g_{νl} = δ^μ_ν` on the regular domain. -/
lemma sum_ginv_mul_gComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (μ ν : Fin 1 ⊕ Fin d) :
    (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x μ l * C.gComp x ν l) =
      if μ = ν then 1 else 0 := by
  have h : (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x μ l * C.gComp x ν l) =
      ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x μ l * C.gComp x l ν := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [C.gComp_symm x ν l]
  rw [h]
  exact C.sum_ginv_mul_g hx μ ν

/-- Derivative of a squared scalar field: `∂_a (φ ^ 2) = 2 φ ∂_a φ`. -/
lemma deriv_sq {d : ℕ} (φ : SpaceTime d → ℝ) (x : SpaceTime d) (hφD : DifferentiableAt ℝ φ x)
    (a : Fin 1 ⊕ Fin d) :
    ∂_ a (fun y => φ y ^ 2) x = 2 * φ x * ∂_ a φ x := by
  have hfun : (fun y => φ y ^ 2) = fun y => φ y * φ y := by funext y; ring
  rw [hfun, SpaceTime.deriv_mul_apply a hφD hφD]
  ring

/-- The conformal correction of `g̃ = φ² g` written with the factor pulled out of the sum. -/
lemma correction_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hφ : φ x ≠ 0) (hφD : DifferentiableAt ℝ φ x) (k i j : Fin 1 ⊕ Fin d) :
    conformalChristoffelCorrection C (fun y => φ y ^ 2) x k i j =
      (φ x)⁻¹ *
        ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l *
          (∂_ i φ x * C.gComp x j l + ∂_ j φ x * C.gComp x i l - ∂_ l φ x * C.gComp x i j) := by
  have hterm : ∀ l : Fin 1 ⊕ Fin d,
      C.ginvComp x k l *
          (2 * φ x * ∂_ i φ x * C.gComp x j l + 2 * φ x * ∂_ j φ x * C.gComp x i l
            - 2 * φ x * ∂_ l φ x * C.gComp x i j) =
        (2 * φ x) * (C.ginvComp x k l *
          (∂_ i φ x * C.gComp x j l + ∂_ j φ x * C.gComp x i l
            - ∂_ l φ x * C.gComp x i j)) := by
    intro l
    ring_nf
  simp only [conformalChristoffelCorrection, deriv_sq φ x hφD]
  rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.mul_sum, pow_two, mul_inv]
  field_simp
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The classical conformal connection formula: the Christoffel symbols of `g̃ = φ² g` are those of
`g` plus the derivatives of the conformal factor,
`Γ̃^k_{ij} = Γ^k_{ij} + δ^k_i ∂_j φ / φ + δ^k_j ∂_i φ / φ - g_{ij} g^{kl} ∂_l φ / φ`. -/
lemma christoffel_conformal_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (hφ : φ x ≠ 0) (hφD : DifferentiableAt ℝ φ x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (k i j : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).christoffel x k i j =
      C.christoffel x k i j + (if k = j then ∂_ i φ x / φ x else 0)
        + (if k = i then ∂_ j φ x / φ x else 0)
        - C.gComp x i j * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * (∂_ l φ x / φ x)) := by
  have hsplit : (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l *
        (∂_ i φ x * C.gComp x j l + ∂_ j φ x * C.gComp x i l - ∂_ l φ x * C.gComp x i j)) =
      ∂_ i φ x * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * C.gComp x j l)
        + ∂_ j φ x * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * C.gComp x i l)
        - C.gComp x i j * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * ∂_ l φ x) := by
    have hterm : ∀ l : Fin 1 ⊕ Fin d,
        C.ginvComp x k l * (∂_ i φ x * C.gComp x j l + ∂_ j φ x * C.gComp x i l
            - ∂_ l φ x * C.gComp x i j) =
          ∂_ i φ x * (C.ginvComp x k l * C.gComp x j l)
            + ∂_ j φ x * (C.ginvComp x k l * C.gComp x i l)
            - C.gComp x i j * (C.ginvComp x k l * ∂_ l φ x) := by
      intro l
      ring
    rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
  have hT : (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * (∂_ l φ x / φ x)) =
      (φ x)⁻¹ * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * ∂_ l φ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [christoffel_conformal C (fun y => φ y ^ 2) x (pow_ne_zero 2 hφ) (hφD.pow 2) hgD,
    correction_sq C φ x hφ hφD, hsplit, sum_ginv_mul_gComp C hx k j,
    sum_ginv_mul_gComp C hx k i, hT]
  split_ifs <;> field_simp <;> ring

/-- The conformal Christoffel symbols of `φ² g` over a base metric that is constant near `x`, so
that the base connection vanishes: `Γ̃^k_{ij} = δ^k_j ∂_i φ / φ + δ^k_i ∂_ j φ / φ
- g_{ij} g^{kl} ∂_l φ / φ`. -/
lemma christoffel_conformal_sq_of_const {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (hφ : φ x ≠ 0) (hφD : DifferentiableAt ℝ φ x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hconst : ∀ᶠ y in nhds x, C.g y = C.g x) (k i j : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).christoffel x k i j =
      (if k = j then ∂_ i φ x / φ x else 0) + (if k = i then ∂_ j φ x / φ x else 0)
        - C.gComp x i j * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * (∂_ l φ x / φ x)) := by
  rw [christoffel_conformal_sq C φ x hx hφ hφD hgD, C.christoffel_const x hconst k i j]
  ring

/-- Derivative of a partial derivative of the conformal factor divided by the factor itself,
`∂_ μ (∂_ a φ / φ)`, the elementary piece of the derivative of the conformal connection. -/
lemma deriv_partial_div {d : ℕ} (μ a : Fin 1 ⊕ Fin d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hφ : φ x ≠ 0) (h2 : DifferentiableAt ℝ (fun y => ∂_ a φ y) x)
    (hφD : DifferentiableAt ℝ φ x) :
    ∂_ μ (fun y => ∂_ a φ y / φ y) x =
      (∂_ μ (fun y => ∂_ a φ y) x * φ x - ∂_ a φ x * ∂_ μ φ x) / φ x ^ 2 :=
  SpaceTime.deriv_div μ h2 hφD hφ

/-- Derivative of a function that vanishes unless a fixed proposition holds. -/
lemma deriv_ite_zero {d : ℕ} (μ : Fin 1 ⊕ Fin d) (P : Prop) [Decidable P]
    {g : SpaceTime d → ℝ} {x : SpaceTime d} :
    ∂_ μ (fun y => if P then g y else 0) x = if P then ∂_ μ g x else 0 := by
  by_cases h : P <;> simp [h, SpaceTime.deriv_const_apply]

end Metrics.Conformal

end GeneralRelativity
