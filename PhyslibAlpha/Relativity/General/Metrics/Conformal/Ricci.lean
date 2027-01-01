/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Finset
public import PhyslibAlpha.Relativity.General.Metrics.Conformal.Christoffel
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Hessian
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.CoordinateMetric.MinkowskiDalembertian
public import Mathlib.Tactic.FieldSimp

/-!

# Ricci curvature of a conformal rescaling

The Ricci tensor of `φ² g`: the quadratic part coming from the shift of the connection, and the
full formula for the conformally flat case `φ² η`

## i. Overview

The Ricci tensor of a metric conformal to flat space is a second-order operator on the conformal
factor. For `g̃ = φ² η` the trace of the Riemann tensor can be evaluated in closed form once the
Christoffel symbols of `g̃` and their derivatives are known: the derivative terms contribute the
quotient rule on `∂_σ φ / φ`, and the quadratic terms contribute the products of the conformal
connection with itself. In four dimensions the result is

`Ric_{σν} = -2 (φ ∂_σ∂_ν φ - 2 ∂_σ φ ∂_ν φ) / φ² - η_{σν} (φ □φ + η^{μτ}∂_μ φ ∂_τ φ) / φ²`,

the trace of which is the Einstein–Fokker identity `R = -6 □φ / φ³` used by Nordström's scalar
theory of gravity. This file continues `Metrics/Conformal/Christoffel.lean` and sits alongside
`CoordinateMetric/Ricci.lean`, whose trace formula it evaluates.

For a general metric `g` the connection of `φ² g` is that of `g` plus the shift
`S^k_{ij} = δ^k_j ∂_i φ / φ + δ^k_i ∂_ j φ / φ - g_{ij} g^{kl} ∂_l φ / φ`. The products of two
shifts in the trace formula are the quadratic part of the Ricci tensor of `φ² g`, and they collapse
to the square of the gradient of `φ`, independently of `g`. The two remaining kinds of term, a
shift paired with a connection of `g` and a derivative of the shift, are evaluated in closed form
in the same section. All of this is the content of Section B.

Every result of Sections B and C is stated for an arbitrary number `d` of spatial coordinates, so
for `n = d + 1` spacetime dimensions: the trace of the shift over one index is `n`, the quadratic
part is `(n - 2)` times `∂_σ φ ∂_ν φ / φ² - g_{σν} |∂φ|² / φ²`, and the two remaining parts carry
the coefficients `(n - 2)` and `n - 1`. Tracing the general conformal Ricci tensor in the
conformally flat case gives `R(φ² g) = -2 d □φ / φ³ + d (3 - d) |∂φ|² / φ⁴`, in which the second
term vanishes exactly in four dimensions; that identity is the Einstein–Fokker identity
`R = -6 □φ / φ³` used by Nordström's scalar theory of gravity. Section D collects the
conformally flat case, where the base metric is `η`, as a corollary of those formulas rather than as
a second computation.

## ii. Key results

The physics comes first: the curvature of `φ² g` in the form a reader can check, then the flat case
that carries the names of the literature, and the bookkeeping of the shift last.

- `ricciComp_conformal_sq_hessian_of_const` : the Hessian form of the Ricci components of `φ² g`,
  `-2 ∇_σ∇_ν φ / φ + 4 ∂_σ φ ∂_ν φ / φ² - g_{σν} □φ / φ - g_{σν} |∂φ|² / φ²`, for a base metric
  constant near the point, so that the connection and the metric derivatives drop out.
- `ricciScalar_conformal_sq_of_const`, `einsteinComp_conformal_sq_of_const` : its trace
  `R(φ² g) = -2 d □φ / φ³ + d (3 - d) |∂φ|² / φ⁴`, which is the Einstein–Fokker identity in four
  dimensions, and its trace reversal.
- `ricciComp_conformal_sq_closed` : the conformal Ricci tensor for an arbitrary base metric, the
  flat and constant-metric Hessian forms above being its special cases.
- `ricciComp_minkowski_conformal_sq`, `ricciComp_minkowski_conformal_sq_hessian` : the Ricci
  components of `φ² η`, in partial-derivative and in Hessian form, as the flat case of the
  constant-metric result.
- `ricciScalar_minkowski_conformal_sq` : the Einstein–Fokker identity `R = -6 □φ / φ³` for the
  scalar curvature of `φ² η`, and `einsteinComp_minkowski_conformal_sq` : the Einstein tensor of
  `φ² η` in Hessian form.
- `gComp_minkowski`, `ginvComp_minkowski` : the components of `CoordinateMetric.minkowski` are those
  of the Minkowski matrix, so the contractions of the flat metric are diagonal.
- `conformalShift` : the shift of the Levi-Civita connection produced by `φ²`, and
  `christoffel_conformal_sq_shift` : the connection of `φ² g` is that of `g` plus this shift.
- `deriv_conformalShift` : the spacetime derivative of the shift, with the derivative of the
  contracted gradient `∑ l, g^{kl} ∂_l φ / φ` split by the product rule.
- `sum_shift_sq` : the quadratic part `∑_{ρl} (S^ρ_{ρl} S^l_{σν} - S^ρ_{νl} S^l_{ρσ})` of the Ricci
  tensor of `φ² g` equals `(n - 2)(∂_σ φ ∂_ ν φ / φ² - g_{σν} g^{τρ} ∂_τ φ ∂_ρ φ / φ²)`, which
  vanishes in two dimensions.
- `sum_shift_cross` : the cross part of the Ricci tensor of `φ² g`, the terms linear in the shift,
  `∑_{ρl} (S^ρ_{ρl} Γ^l_{σν} + Γ^ρ_{ρl} S^l_{σν} - S^ρ_{νl} Γ^l_{ρσ} - Γ^ρ_{νl} S^l_{ρσ})`.
- `deriv_part_conformalShift` : the derivative part of the Ricci tensor of `φ² g`, the terms with
  a derivative of the shift, `∑_ρ (∂_ρ S^ρ_{σν} - ∂_ν S^ρ_{ρσ})`, in terms of the second
  derivatives of `φ` and the derivatives of the metric and its inverse.
- `ricciComp_conformal_sq_general` : the Ricci tensor of `φ² g` is that of `g` plus the three
  parts of the shift, which `ricciComp_conformal_sq_closed` then evaluates.

## iii. Table of contents

- A. Components of the Minkowski metric
- B. The connection shift of `φ² g`
- C. The general conformal Ricci tensor
- D. The conformally flat case from the constant-metric form

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D, the conformal transformation of the Ricci tensor.
  [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=83). [ref: Carroll1997]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Conformal

open CoordinateMetric SpaceTime Filter

/-!

## A. Components of the Minkowski metric

The flat metric is constant, so its components are those of the Minkowski matrix, and the
contractions of the flat metric keep only the diagonal entries.

-/

/-- The covariant components of the Minkowski metric are those of the Minkowski matrix. -/
lemma gComp_minkowski (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (CoordinateMetric.minkowski 3).gComp x μ ν = minkowskiMatrix μ ν := by
  simp [CoordinateMetric.gComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]

/-- The contravariant components of the Minkowski metric are those of the Minkowski matrix. -/
lemma ginvComp_minkowski (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (CoordinateMetric.minkowski 3).ginvComp x μ ν = minkowskiMatrix μ ν := by
  simp [CoordinateMetric.ginvComp, CoordinateMetric.minkowski, CoordinateMetric.const,
    CoordinateMetric.ofInvLeft, realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]

/-!

## B. The connection shift of `φ² g`

The general conformal Ricci tensor is computed by writing the connection of `φ² g` as that of `g`
plus a shift `S` built from `∂φ / φ`. The products of two shifts are the quadratic part of the
Ricci tensor, and they collapse to the square of the gradient of the factor.

-/

/-- The shift of the Levi-Civita connection produced by the conformal factor `φ²`:
`S^k_{ij} = δ^k_j ∂_i φ / φ + δ^k_i ∂_ j φ / φ - g_{ij} g^{kl} ∂_l φ / φ`. -/
noncomputable def conformalShift {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) : ℝ :=
  (if k = j then ∂_ i φ x / φ x else 0) + (if k = i then ∂_ j φ x / φ x else 0)
    - C.gComp x i j * (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x k l * (∂_ l φ x / φ x))

/-- The Christoffel symbols of `φ² g` are those of `g` plus the conformal shift of the factor
`φ`. -/
lemma christoffel_conformal_sq_shift {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (hφ : φ x ≠ 0) (hφD : DifferentiableAt ℝ φ x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (k i j : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).christoffel x k i j =
      C.christoffel x k i j + conformalShift C φ x k i j := by
  rw [christoffel_conformal_sq C φ x hx hφ hφD hgD]
  simp only [conformalShift]
  ring

/-- The conformal shift is symmetric in its two lower indices. -/
lemma shift_symm {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (k i j : Fin 1 ⊕ Fin d) : conformalShift C φ x k i j = conformalShift C φ x k j i := by
  simp only [conformalShift, gComp_symm C x j i]
  by_cases h : k = j <;> by_cases h' : k = i <;> simp [h, h', eq_comm] <;> ring

/-- A covariant index of the shift contracted with the metric gives the gradient of the factor:
`∑ ρ, g_{ρl} g^{ρm} ∂_m φ / φ = ∂_l φ / φ`. -/
lemma sum_g_mul_ginvGrad {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (l : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d,
        C.gComp x ρ l * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
      = ∂_ l φ x / φ x := by
  have hstep : ∀ m : Fin 1 ⊕ Fin d,
      (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ l * C.ginvComp x ρ m) = if l = m then 1 else 0 := by
    intro m
    have h := C.sum_g_mul_ginv hx l m
    rw [← h]
    exact Finset.sum_congr rfl fun ρ _ => by rw [gComp_symm C x ρ l]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hgroup : (∑ m : Fin 1 ⊕ Fin d, ∑ ρ : Fin 1 ⊕ Fin d,
        C.gComp x ρ l * (C.ginvComp x ρ m * (∂_ m φ x / φ x)))
      = ∑ m : Fin 1 ⊕ Fin d, (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ l * C.ginvComp x ρ m)
          * (∂_ m φ x / φ x) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hgroup]
  have hif : (∑ m : Fin 1 ⊕ Fin d, (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ l * C.ginvComp x ρ m)
        * (∂_ m φ x / φ x))
      = ∑ m : Fin 1 ⊕ Fin d, (if l = m then (1 : ℝ) else 0) * (∂_ m φ x / φ x) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hstep m]
  rw [hif]
  simp

/-- The gradient contracted with the metric and the inverse metric: `∑ l, g_{νl} g^{lm} ∂_m φ / φ
= ∂_ν φ / φ`. -/
lemma sum_g_mul_ginvGrad_vec {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (ν : Fin 1 ⊕ Fin d) :
    (∑ l : Fin 1 ⊕ Fin d,
        C.gComp x ν l * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x)))
      = ∂_ ν φ x / φ x := by
  rw [← sum_g_mul_ginvGrad C φ x hx ν]
  exact Finset.sum_congr rfl fun l _ => by rw [gComp_symm C x l ν]

/-- The trace of the shift over its upper and first lower index,
`∑ ρ, S^ρ_{ρl} = (d + 1) ∂_l φ / φ`, whose coefficient is the number `1 + d` of coordinates. -/
lemma sum_shift_diag {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (l : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, conformalShift C φ x ρ ρ l) = ((d : ℝ) + 1) * (∂_ l φ x / φ x) := by
  have hterm : ∀ ρ : Fin 1 ⊕ Fin d, conformalShift C φ x ρ ρ l =
      (if ρ = l then ∂_ ρ φ x / φ x else 0) + (∂_ l φ x / φ x)
        - C.gComp x ρ l * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) := by
    intro ρ
    simp only [conformalShift]
    simp
  rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_g_mul_ginvGrad C φ x hx l]
  have h1 : (∑ ρ : Fin 1 ⊕ Fin d, (if ρ = l then ∂_ ρ φ x / φ x else 0))
      = ∂_ l φ x / φ x := by simp
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  ring

/-- The gradient of the factor contracted with the shift:
`∑ l, ∂_l φ / φ · S^l_{ρσ} = 2 (∂_ρ φ / φ)(∂_σ φ / φ) - g_{ρσ} (∂φ)²`. -/
lemma sum_grad_mul_shift {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (ρ σ : Fin 1 ⊕ Fin d) :
    (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * conformalShift C φ x l ρ σ) =
      2 * (∂_ ρ φ x / φ x) * (∂_ σ φ x / φ x)
        - C.gComp x ρ σ *
            (∑ ρ : Fin 1 ⊕ Fin d,
              (∂_ ρ φ x / φ x) * (∑ m : Fin 1 ⊕ Fin d,
                C.ginvComp x ρ m * (∂_ m φ x / φ x))) := by
  have hterm : ∀ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * conformalShift C φ x l ρ σ =
      (if l = σ then (∂_ l φ x / φ x) * (∂_ ρ φ x / φ x) else 0)
        + (if l = ρ then (∂_ l φ x / φ x) * (∂_ σ φ x / φ x) else 0)
        - (∂_ l φ x / φ x) * (C.gComp x ρ σ *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro l
    simp only [conformalShift]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ l : Fin 1 ⊕ Fin d, (if l = σ then (∂_ l φ x / φ x) * (∂_ ρ φ x / φ x) else 0))
      = (∂_ σ φ x / φ x) * (∂_ ρ φ x / φ x) := by simp
  have h2 : (∑ l : Fin 1 ⊕ Fin d, (if l = ρ then (∂_ l φ x / φ x) * (∂_ σ φ x / φ x) else 0))
      = (∂_ ρ φ x / φ x) * (∂_ σ φ x / φ x) := by simp
  have h3 : (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * (C.gComp x ρ σ *
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x)))) =
      C.gComp x ρ σ * (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) *
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h1, h2, h3]
  ring

/-- The metric contracted with the shift:
`∑ l, g_{νl} S^l_{ρσ} = g_{νσ} ∂_ρ φ / φ + g_{νρ} ∂_σ φ / φ - g_{ρσ} ∂_ν φ / φ`. -/
lemma sum_g_mul_shift {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (ν ρ σ : Fin 1 ⊕ Fin d) :
    (∑ l : Fin 1 ⊕ Fin d, C.gComp x ν l * conformalShift C φ x l ρ σ) =
      C.gComp x ν σ * (∂_ ρ φ x / φ x) + C.gComp x ν ρ * (∂_ σ φ x / φ x)
        - C.gComp x ρ σ * (∂_ ν φ x / φ x) := by
  have hterm : ∀ l : Fin 1 ⊕ Fin d, C.gComp x ν l * conformalShift C φ x l ρ σ =
      (if l = σ then C.gComp x ν l * (∂_ ρ φ x / φ x) else 0)
        + (if l = ρ then C.gComp x ν l * (∂_ σ φ x / φ x) else 0)
        - C.gComp x ρ σ * (C.gComp x ν l *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro l
    simp only [conformalShift]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ l : Fin 1 ⊕ Fin d, (if l = σ then C.gComp x ν l * (∂_ ρ φ x / φ x) else 0))
      = C.gComp x ν σ * (∂_ ρ φ x / φ x) := by simp
  have h2 : (∑ l : Fin 1 ⊕ Fin d, (if l = ρ then C.gComp x ν l * (∂_ σ φ x / φ x) else 0))
      = C.gComp x ν ρ * (∂_ σ φ x / φ x) := by simp
  have h3 : (∑ l : Fin 1 ⊕ Fin d, C.gComp x ρ σ * (C.gComp x ν l *
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x)))) =
      C.gComp x ρ σ * (∂_ ν φ x / φ x) := by
    rw [← Finset.mul_sum, sum_g_mul_ginvGrad_vec C φ x hx ν]
  rw [h1, h2, h3]

/-- The inverse metric contracted with the metric and a covector: `∑_{ρl} g_{ρσ} g^{ρl} Y_l = Y_σ`.
-/
lemma sum_g_ginv_mul_deriv {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) (hx : x ∈ C.domain)
    (σ : Fin 1 ⊕ Fin d) (Y : Fin 1 ⊕ Fin d → ℝ) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        C.gComp x ρ σ * (C.ginvComp x ρ l * Y l)) = Y σ := by
  have hs : ∀ l : Fin 1 ⊕ Fin d,
      (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ σ * C.ginvComp x ρ l) = if σ = l then 1 else 0 := by
    intro l
    rw [← C.sum_g_mul_ginv hx σ l]
    exact Finset.sum_congr rfl fun ρ _ => by rw [gComp_symm C x ρ σ]
  have hflip : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        C.gComp x ρ σ * (C.ginvComp x ρ l * Y l))
      = ∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
          C.gComp x ρ σ * C.ginvComp x ρ l * Y l :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hflip, Finset.sum_comm]
  have hgrp : (∑ l : Fin 1 ⊕ Fin d, ∑ ρ : Fin 1 ⊕ Fin d,
        C.gComp x ρ σ * C.ginvComp x ρ l * Y l)
      = ∑ l : Fin 1 ⊕ Fin d,
          (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ σ * C.ginvComp x ρ l) * Y l :=
    Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
  rw [hgrp, Finset.sum_congr rfl (fun l _ => by rw [hs l]), Finset.sum_ite_mul σ 1 Y, one_mul]

/-- The shift expanded at a fixed upper index. -/
lemma conformalShift_apply {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (k i j : Fin 1 ⊕ Fin d) :
    conformalShift C φ x k i j =
      (if k = j then ∂_ i φ x / φ x else 0) + (if k = i then ∂_ j φ x / φ x else 0)
        - C.gComp x i j * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x k m * (∂_ m φ x / φ x)) := by
  simp only [conformalShift]

/-- The first half of the quadratic part of the conformal Ricci tensor,
`∑_{ρl} S^ρ_{ρl} S^l_{νσ}`, reduced with the trace of the shift. -/
lemma sum_shift_sq_left {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (ν σ : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        conformalShift C φ x ρ ρ l * conformalShift C φ x l ν σ) =
      2 * ((d : ℝ) + 1) * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))
        - ((d : ℝ) + 1) * C.gComp x ν σ * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))) := by
  rw [Finset.sum_comm]
  have h : ∀ l : Fin 1 ⊕ Fin d,
      (∑ ρ : Fin 1 ⊕ Fin d, conformalShift C φ x ρ ρ l * conformalShift C φ x l ν σ)
      = ((d : ℝ) + 1) * (∂_ l φ x / φ x) * conformalShift C φ x l ν σ := by
    intro l
    rw [← Finset.sum_mul, sum_shift_diag C φ x hx l]
  rw [Finset.sum_congr rfl (fun l _ => h l)]
  have h4 : (∑ l : Fin 1 ⊕ Fin d, ((d : ℝ) + 1) * (∂_ l φ x / φ x) * conformalShift C φ x l ν σ)
      = ((d : ℝ) + 1) * (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * conformalShift C φ x l ν σ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h4, sum_grad_mul_shift C φ x ν σ]
  ring

/-- The inner sum `∑_l S^ρ_{νl} S^l_{ρσ}` of the second half of the quadratic part, split
into a diagonal term and the terms in the gradient and the metric. -/
lemma sum_shift_sq_inner {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (ν σ : Fin 1 ⊕ Fin d) (ρ : Fin 1 ⊕ Fin d) :
    (∑ l : Fin 1 ⊕ Fin d, conformalShift C φ x ρ ν l * conformalShift C φ x l ρ σ) =
      (∂_ ν φ x / φ x) * conformalShift C φ x ρ ρ σ
        + (if ρ = ν then 2 * (∂_ ρ φ x / φ x) * (∂_ σ φ x / φ x)
            - C.gComp x ρ σ * (∑ r : Fin 1 ⊕ Fin d, (∂_ r φ x / φ x) *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x r m * (∂_ m φ x / φ x))) else 0)
        - (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            (C.gComp x ν σ * (∂_ ρ φ x / φ x) + C.gComp x ν ρ * (∂_ σ φ x / φ x)
              - C.gComp x ρ σ * (∂_ ν φ x / φ x)) := by
  have hS : ∀ l : Fin 1 ⊕ Fin d, conformalShift C φ x ρ ν l =
      (if ρ = l then ∂_ ν φ x / φ x else 0) + (if ρ = ν then ∂_ l φ x / φ x else 0)
        - C.gComp x ν l * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) := by
    intro l
    simp only [conformalShift]
  simp only [hS, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : (∑ l : Fin 1 ⊕ Fin d,
      (if ρ = l then ∂_ ν φ x / φ x else 0) * conformalShift C φ x l ρ σ)
      = (∂_ ν φ x / φ x) * conformalShift C φ x ρ ρ σ := Finset.sum_ite_mul ρ _ _
  have hB : (∑ l : Fin 1 ⊕ Fin d,
      (if ρ = ν then ∂_ l φ x / φ x else 0) * conformalShift C φ x l ρ σ)
      = if ρ = ν then
          ∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * conformalShift C φ x l ρ σ
        else 0 := by
    by_cases h : ρ = ν <;> simp [h]
  have hC : (∑ l : Fin 1 ⊕ Fin d,
      C.gComp x ν l * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        conformalShift C φ x l ρ σ) =
      (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (∑ l : Fin 1 ⊕ Fin d, C.gComp x ν l * conformalShift C φ x l ρ σ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hA, hB, hC, sum_grad_mul_shift C φ x ρ σ, sum_g_mul_shift C φ x hx ν ρ σ]

/--The gradient cross terms of the quadratic part of the conformal Ricci tensor: the contracted
gradient `∑_m g^{ρm} ∂_m φ / φ` against the shift row
`g_{νσ} ∂_ρ φ / φ + g_{νρ} ∂_σ φ / φ - g_{ρσ} ∂_ν φ / φ` collapses, by the inverse-metric identity,
to the metric times the squared gradient. -/
lemma sum_ginvGrad_mul_shift_row {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (ν σ : Fin 1 ⊕ Fin d) :
(∑ ρ : Fin 1 ⊕ Fin d,
    (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
      (C.gComp x ν σ * (∂_ ρ φ x / φ x) + C.gComp x ν ρ * (∂_ σ φ x / φ x)
        - C.gComp x ρ σ * (∂_ ν φ x / φ x)))
    = C.gComp x ν σ * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
        + (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
        - (∂_ ν φ x / φ x) * (∂_ σ φ x / φ x) := by
  have hlin : ∀ ρ : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (C.gComp x ν σ * (∂_ ρ φ x / φ x) + C.gComp x ν ρ * (∂_ σ φ x / φ x)
          - C.gComp x ρ σ * (∂_ ν φ x / φ x))
      = (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (C.gComp x ν σ * (∂_ ρ φ x / φ x))
        + (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            (C.gComp x ν ρ * (∂_ σ φ x / φ x))
        - (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            (C.gComp x ρ σ * (∂_ ν φ x / φ x)) := fun ρ => by ring
  have e1 : (∑ ρ : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (C.gComp x ν σ * (∂_ ρ φ x / φ x)))
      = C.gComp x ν σ * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have e2 : (∑ ρ : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (C.gComp x ν ρ * (∂_ σ φ x / φ x)))
      = (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x) := by
    have hsplit : (∑ ρ : Fin 1 ⊕ Fin d,
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (C.gComp x ν ρ * (∂_ σ φ x / φ x)))
        = (∂_ σ φ x / φ x) * (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ν ρ *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [hsplit, sum_g_mul_ginvGrad_vec C φ x hx ν]
  have e3 : (∑ ρ : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (C.gComp x ρ σ * (∂_ ν φ x / φ x)))
      = (∂_ ν φ x / φ x) * (∂_ σ φ x / φ x) := by
    have hsym : ∀ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ σ = C.gComp x σ ρ :=
      fun ρ => gComp_symm C x ρ σ
    have hsplit : (∑ ρ : Fin 1 ⊕ Fin d,
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (C.gComp x ρ σ * (∂_ ν φ x / φ x)))
        = (∂_ ν φ x / φ x) * (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x σ ρ *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by rw [hsym ρ]; ring
    rw [hsplit, sum_g_mul_ginvGrad_vec C φ x hx σ]
  rw [Finset.sum_congr rfl (fun ρ _ => hlin ρ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    e1, e2, e3]


/-- The second half of the quadratic part of the conformal Ricci tensor,
`∑_{ρl} S^ρ_{νl} S^l_{ρσ}`, summed over the outer index. -/
lemma sum_shift_sq_right {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (ν σ : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        conformalShift C φ x ρ ν l * conformalShift C φ x l ρ σ) =
      ((d : ℝ) + 3) * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))
        - 2 * C.gComp x ν σ * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))) := by
  rw [Finset.sum_congr rfl (fun ρ _ => sum_shift_sq_inner C φ x hx ν σ ρ)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2 : (∑ ρ : Fin 1 ⊕ Fin d, (if ρ = ν then 2 * (∂_ ρ φ x / φ x) * (∂_ σ φ x / φ x)
      - C.gComp x ρ σ * (∑ r : Fin 1 ⊕ Fin d, (∂_ r φ x / φ x) *
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x r m * (∂_ m φ x / φ x))) else 0))
      = 2 * (∂_ ν φ x / φ x) * (∂_ σ φ x / φ x)
        - C.gComp x ν σ * (∑ r : Fin 1 ⊕ Fin d, (∂_ r φ x / φ x) *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x r m * (∂_ m φ x / φ x))) := by
    simp
  have h1 : (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ν φ x / φ x) * conformalShift C φ x ρ ρ σ)
      = ((d : ℝ) + 1) * ((∂_ ν φ x / φ x) * (∂_ σ φ x / φ x)) := by
    rw [← Finset.mul_sum, sum_shift_diag C φ x hx σ]
    ring
  rw [h1, h2, sum_ginvGrad_mul_shift_row C φ x hx ν σ]
  ring

/-- The quadratic part `∑_{ρl} (S^ρ_{ρl} S^l_{νσ} - S^ρ_{νl} S^l_{ρσ})` of the conformal Ricci
tensor is `(n - 2)` times the gradient terms, and so vanishes in two dimensions. -/
lemma sum_shift_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        (conformalShift C φ x ρ ρ l * conformalShift C φ x l ν σ
          - conformalShift C φ x ρ ν l * conformalShift C φ x l ρ σ))
      = ((d : ℝ) - 1) * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
          - C.gComp x σ ν * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))) := by
  simp only [Finset.sum_sub_distrib]
  rw [sum_shift_sq_left C φ x hx ν σ, sum_shift_sq_right C φ x hx ν σ, gComp_symm C x σ ν]
  ring

/-- Derivative of the conformal connection shift. -/
lemma deriv_conformalShift {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hφ : φ x ≠ 0) (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x) (hφD : DifferentiableAt ℝ φ x)
    (μ k i j : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y => conformalShift C φ y k i j) x =
      (if k = j then
          (∂_ μ (fun y => ∂_ i φ y) x * φ x - ∂_ i φ x * ∂_ μ φ x) / φ x ^ 2
        else 0)
      + (if k = i then
          (∂_ μ (fun y => ∂_ j φ y) x * φ x - ∂_ j φ x * ∂_ μ φ x) / φ x ^ 2
        else 0)
      - (∂_ μ (fun y => C.gComp y i j) x * (∑ l, C.ginvComp x k l * (∂_ l φ x / φ x))
          + C.gComp x i j * ∑ l, (∂_ μ (fun y => C.ginvComp y k l) x * (∂_ l φ x / φ x)
              + C.ginvComp x k l *
                ((∂_ μ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ μ φ x) / φ x ^ 2))) := by
  have hsp : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y / φ y) x :=
    fun a => by fun_prop
  have hterm : ∀ l : Fin 1 ⊕ Fin d,
      DifferentiableAt ℝ (fun y => C.ginvComp y k l * (∂_ l φ y / φ y)) x :=
    fun l => by fun_prop
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ l, C.ginvComp y k l * (∂_ l φ y / φ y)) x := by
    fun_prop
  have hif : ∀ (P : Prop) [Decidable P] (a : Fin 1 ⊕ Fin d),
      DifferentiableAt ℝ (fun y => if P then ∂_ a φ y / φ y else 0) x := by
    intro P _ a
    by_cases hP : P
    · simpa only [hP, ite_true] using hsp a
    · simpa only [hP, ite_false] using differentiableAt_const (0 : ℝ)
  have hadd : DifferentiableAt ℝ
      (fun y => (if k = j then ∂_ i φ y / φ y else 0)
        + (if k = i then ∂_ j φ y / φ y else 0)) x :=
    (hif (k = j) i).add (hif (k = i) j)
  have hmul : DifferentiableAt ℝ
      (fun y => C.gComp y i j * ∑ l, C.ginvComp y k l * (∂_ l φ y / φ y)) x :=
    (hgD i j).mul hsum
  simp only [conformalShift]
  rw [SpaceTime.deriv_sub_apply μ hadd hmul]
  rw [SpaceTime.deriv_add_apply μ (hif (k = j) i) (hif (k = i) j)]
  rw [SpaceTime.deriv_mul_apply μ (hgD i j) hsum]
  rw [deriv_ite_zero μ (k = j) (g := fun y => ∂_ i φ y / φ y)]
  rw [deriv_ite_zero μ (k = i) (g := fun y => ∂_ j φ y / φ y)]
  rw [deriv_partial_div μ i φ x hφ (h2 i) hφD]
  rw [deriv_partial_div μ j φ x hφ (h2 j) hφD]
  rw [SpaceTime.deriv_sum_apply μ Finset.univ (fun l y => C.ginvComp y k l * (∂_ l φ y / φ y))
    fun l _ => hterm l]
  have hsumEq : (∑ l, ∂_ μ (fun y => C.ginvComp y k l * (∂_ l φ y / φ y)) x)
      = ∑ l, (∂_ μ (fun y => C.ginvComp y k l) x * (∂_ l φ x / φ x)
          + C.ginvComp x k l *
            ((∂_ μ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ μ φ x) / φ x ^ 2)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [SpaceTime.deriv_mul_apply μ (hgd k l) (hsp l), deriv_partial_div μ l φ x hφ (h2 l) hφD]
  rw [hsumEq]

/-- First cross sum: the contracted shift at a lower index. -/
lemma sum_shift_cross_left {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        C.christoffel x ρ ρ l * conformalShift C φ x l σ ν) =
      (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ ν * (∂_ σ φ x / φ x))
        + (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ σ * (∂_ ν φ x / φ x))
        - C.gComp x σ ν * (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            C.christoffel x ρ ρ l * (∑ m : Fin 1 ⊕ Fin d,
              C.ginvComp x l m * (∂_ m φ x / φ x))) := by
  have hterm : ∀ (ρ l : Fin 1 ⊕ Fin d),
      C.christoffel x ρ ρ l * conformalShift C φ x l σ ν =
        C.christoffel x ρ ρ l * (if l = ν then ∂_ σ φ x / φ x else 0)
          + C.christoffel x ρ ρ l * (if l = σ then ∂_ ν φ x / φ x else 0)
          - C.gComp x σ ν * (C.christoffel x ρ ρ l *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro ρ l
    rw [conformalShift_apply]
    ring
  have hA : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      C.christoffel x ρ ρ l * (if l = ν then ∂_ σ φ x / φ x else 0))
      = ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ ν * (∂_ σ φ x / φ x) :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_mul_ite ν _ _
  have hB : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      C.christoffel x ρ ρ l * (if l = σ then ∂_ ν φ x / φ x else 0))
      = ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ σ * (∂_ ν φ x / φ x) :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_mul_ite σ _ _
  have hinner : ∀ ρ : Fin 1 ⊕ Fin d,
      (∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ l * conformalShift C φ x l σ ν) =
        (∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ l * (if l = ν then ∂_ σ φ x / φ x else 0))
          + (∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ l * (if l = σ then ∂_ ν φ x / φ x else 0))
          - C.gComp x σ ν * (∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ l *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro ρ
    rw [Finset.sum_congr rfl (fun l _ => hterm ρ l), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun ρ _ => hinner ρ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hA, hB, ← Finset.mul_sum]

/-- Second cross sum: the diagonal of the shift against the remaining connection. -/
lemma sum_shift_cross_diag {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        conformalShift C φ x ρ ρ l * C.christoffel x l σ ν) =
      ((d : ℝ) + 1) * (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * C.christoffel x l σ ν) := by
  rw [Finset.sum_comm]
  have h : ∀ l : Fin 1 ⊕ Fin d,
      (∑ ρ : Fin 1 ⊕ Fin d, conformalShift C φ x ρ ρ l * C.christoffel x l σ ν)
        = ((d : ℝ) + 1) * (∂_ l φ x / φ x) * C.christoffel x l σ ν := by
    intro l
    rw [← Finset.sum_mul, sum_shift_diag C φ x hx l]
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Third cross sum: a lower index of the shift against the remaining connection. -/
lemma sum_shift_cross_mixed {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        C.christoffel x ρ σ l * conformalShift C φ x l ρ ν) =
      (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) * C.christoffel x ρ σ ν)
        + (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ρ * (∂_ ν φ x / φ x))
        - (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ σ l *
            C.gComp x ρ ν * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
  have hterm : ∀ (ρ l : Fin 1 ⊕ Fin d),
      C.christoffel x ρ σ l * conformalShift C φ x l ρ ν =
        (if l = ν then ∂_ ρ φ x / φ x else 0) * C.christoffel x ρ σ l
          + C.christoffel x ρ σ l * (if l = ρ then ∂_ ν φ x / φ x else 0)
          - C.gComp x ρ ν * (C.christoffel x ρ σ l *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro ρ l
    rw [conformalShift_apply]
    ring
  have hAsum : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      (if l = ν then ∂_ ρ φ x / φ x else 0) * C.christoffel x ρ σ l)
      = ∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) * C.christoffel x ρ σ ν :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_ite_mul' ν _ _
  have hBsum : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      C.christoffel x ρ σ l * (if l = ρ then ∂_ ν φ x / φ x else 0))
      = ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ρ * (∂_ ν φ x / φ x) :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_mul_ite ρ _ _
  have hinner : ∀ ρ : Fin 1 ⊕ Fin d,
      (∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ σ l * conformalShift C φ x l ρ ν) =
        (∑ l : Fin 1 ⊕ Fin d, (if l = ν then ∂_ ρ φ x / φ x else 0) * C.christoffel x ρ σ l)
          + (∑ l : Fin 1 ⊕ Fin d,
              C.christoffel x ρ σ l * (if l = ρ then ∂_ ν φ x / φ x else 0))
          - C.gComp x ρ ν * (∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ σ l *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro ρ
    rw [Finset.sum_congr rfl (fun l _ => hterm ρ l), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun ρ _ => hinner ρ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hAsum, hBsum]
  have h3 : (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ ν * (∑ l : Fin 1 ⊕ Fin d,
      C.christoffel x ρ σ l * (∑ m : Fin 1 ⊕ Fin d,
        C.ginvComp x l m * (∂_ m φ x / φ x))))
      = ∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ σ l *
          C.gComp x ρ ν * (∑ m : Fin 1 ⊕ Fin d,
            C.ginvComp x l m * (∂_ m φ x / φ x)) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h3]

/-- Fourth cross sum: a lower index of the shift against the remaining connection, swapped. -/
lemma sum_shift_cross_swapped {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        conformalShift C φ x ρ σ l * C.christoffel x l ρ ν) =
      (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ ν * (∂_ σ φ x / φ x))
        + (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * C.christoffel x l σ ν)
        - (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.gComp x σ l *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            C.christoffel x l ρ ν) := by
  have hterm : ∀ (ρ l : Fin 1 ⊕ Fin d),
      conformalShift C φ x ρ σ l * C.christoffel x l ρ ν =
        (if ρ = l then ∂_ σ φ x / φ x else 0) * C.christoffel x l ρ ν
          + C.christoffel x l ρ ν * (if ρ = σ then ∂_ l φ x / φ x else 0)
          - C.gComp x σ l * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
              C.christoffel x l ρ ν := by
    intro ρ l
    rw [conformalShift_apply]
    ring
  have hAsum : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      (if ρ = l then ∂_ σ φ x / φ x else 0) * C.christoffel x l ρ ν)
      = ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ ν * (∂_ σ φ x / φ x) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_ite_mul ρ (∂_ σ φ x / φ x) (fun l => C.christoffel x l ρ ν)]
    ring
  have hBsum : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      C.christoffel x l ρ ν * (if ρ = σ then ∂_ l φ x / φ x else 0))
      = ∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * C.christoffel x l σ ν := by
    have h1 : ∀ ρ : Fin 1 ⊕ Fin d,
        (∑ l : Fin 1 ⊕ Fin d,
          C.christoffel x l ρ ν * (if ρ = σ then ∂_ l φ x / φ x else 0))
          = if ρ = σ then (∑ l : Fin 1 ⊕ Fin d,
              C.christoffel x l ρ ν * (∂_ l φ x / φ x)) else 0 := by
      intro ρ
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun ρ _ => h1 ρ)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hinner : ∀ ρ : Fin 1 ⊕ Fin d,
      (∑ l : Fin 1 ⊕ Fin d, conformalShift C φ x ρ σ l * C.christoffel x l ρ ν) =
        (∑ l : Fin 1 ⊕ Fin d, (if ρ = l then ∂_ σ φ x / φ x else 0) *
            C.christoffel x l ρ ν)
          + (∑ l : Fin 1 ⊕ Fin d,
              C.christoffel x l ρ ν * (if ρ = σ then ∂_ l φ x / φ x else 0))
          - (∑ l : Fin 1 ⊕ Fin d, C.gComp x σ l *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
              C.christoffel x l ρ ν) := by
    intro ρ
    rw [Finset.sum_congr rfl (fun l _ => hterm ρ l), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun ρ _ => hinner ρ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hAsum, hBsum]

/-- The cross part of the conformal Ricci tensor, in closed form. -/
lemma sum_shift_cross {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hx : x ∈ C.domain) (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
        (C.christoffel x ρ ρ l * conformalShift C φ x l σ ν
          + conformalShift C φ x ρ ρ l * C.christoffel x l σ ν
          - C.christoffel x ρ σ l * conformalShift C φ x l ρ ν
          - conformalShift C φ x ρ σ l * C.christoffel x l ρ ν)) =
      ((d : ℝ) - 1) * (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * C.christoffel x l σ ν)
        - C.gComp x σ ν * (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            C.christoffel x ρ ρ l * (∑ m : Fin 1 ⊕ Fin d,
              C.ginvComp x l m * (∂_ m φ x / φ x)))
        + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ σ l *
            C.gComp x ρ ν * (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x l m * (∂_ m φ x / φ x)))
        + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.gComp x σ l *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            C.christoffel x l ρ ν) := by
  have hsplit : (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
      (C.christoffel x ρ ρ l * conformalShift C φ x l σ ν
        + conformalShift C φ x ρ ρ l * C.christoffel x l σ ν
        - C.christoffel x ρ σ l * conformalShift C φ x l ρ ν
        - conformalShift C φ x ρ σ l * C.christoffel x l ρ ν))
      = (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
          C.christoffel x ρ ρ l * conformalShift C φ x l σ ν)
        + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            conformalShift C φ x ρ ρ l * C.christoffel x l σ ν)
        - (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            C.christoffel x ρ σ l * conformalShift C φ x l ρ ν)
        - (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            conformalShift C φ x ρ σ l * C.christoffel x l ρ ν) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, sum_shift_cross_left C φ x σ ν, sum_shift_cross_diag C φ x hx σ ν,
    sum_shift_cross_mixed C φ x σ ν, sum_shift_cross_swapped C φ x σ ν]
  have hsym : (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ρ * (∂_ ν φ x / φ x))
      = ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ρ σ * (∂_ ν φ x / φ x) :=
    Finset.sum_congr rfl fun ρ _ => by rw [C.christoffel_symm x ρ σ ρ]
  rw [hsym]
  ring

/-- The derivative part of the conformal Ricci tensor, first half: the sum of the derivatives
`∑ ρ, ∂_ρ S^ρ_{σν}` of the shift over its first lower index. -/
lemma sum_deriv_conformalShift_first {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hφ : φ x ≠ 0)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x) (hφD : DifferentiableAt ℝ φ x)
    (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => conformalShift C φ y ρ σ ν) x) =
      ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2
        + (∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2)
      - (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
      - C.gComp x σ ν *
          ((∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
              ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2))) := by
  rw [Finset.sum_congr rfl
    (fun ρ _ => deriv_conformalShift C φ x hφ hgD hgd h2 hφD ρ ρ σ ν)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ ρ : Fin 1 ⊕ Fin d, (if ρ = ν then
      (∂_ ρ (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ρ φ x) / φ x ^ 2 else 0))
      = (∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2 := by simp
  have h2' : (∑ ρ : Fin 1 ⊕ Fin d, (if ρ = σ then
      (∂_ ρ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ ρ φ x) / φ x ^ 2 else 0))
      = (∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2 := by simp
  have h3 : (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x σ ν *
        (∑ l : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)
          + ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
              ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)))
      = C.gComp x σ ν *
          ((∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
              ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2))) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib]
  rw [h1, h2', h3]
  ring

/-- The derivative part of the conformal Ricci tensor, second half: the sum of the derivatives
`∑ ρ, ∂_ν S^ρ_{ρσ}` of the shift over its upper and second lower index. -/
lemma sum_deriv_conformalShift_second {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (hφ : φ x ≠ 0)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x) (hφD : DifferentiableAt ℝ φ x)
    (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => conformalShift C φ y ρ ρ σ) x) =
      ((d : ℝ) + 1) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2)
      - (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
      - (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
          C.gComp x ρ σ * (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))) := by
  rw [Finset.sum_congr rfl
    (fun ρ _ => deriv_conformalShift C φ x hφ hgD hgd h2 hφD ν ρ ρ σ)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_true]
  have h1 : (∑ ρ : Fin 1 ⊕ Fin d, (if ρ = σ then
      (∂_ ν (fun y => ∂_ ρ φ y) x * φ x - ∂_ ρ φ x * ∂_ ν φ x) / φ x ^ 2 else 0))
      = (∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2 := by simp
  have h2' : (∑ _r : Fin 1 ⊕ Fin d,
      (∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2)
      = ((d : ℝ) + 1) *
          ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have h3 : (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ σ *
        (∑ l : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)
          + ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
              ((∂_ ν (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ν φ x) / φ x ^ 2)))
      = (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            C.gComp x ρ σ * (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)))
        + ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2) := by
    have hsplit : ∀ ρ : Fin 1 ⊕ Fin d,
        C.gComp x ρ σ *
            (∑ l : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)
              + ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                  ((∂_ ν (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ν φ x) / φ x ^ 2))
          = C.gComp x ρ σ *
              (∑ l : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
            + C.gComp x ρ σ *
              (∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                  ((∂_ ν (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ν φ x) / φ x ^ 2)) :=
      fun ρ => by ring
    have hA : (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x ρ σ *
          (∑ l : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)))
        = ∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            C.gComp x ρ σ * (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)) :=
      Finset.sum_congr rfl fun ρ _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun ρ _ => hsplit ρ), Finset.sum_add_distrib, hA]
    congr 1
    simp only [Finset.mul_sum]
    exact sum_g_ginv_mul_deriv C x hx σ _
  rw [h1, h2', h3]
  ring

/-- The derivative part of the Ricci tensor of `φ² g`, the terms with a derivative of the
connection shift: `∑_ρ (∂_ρ S^ρ_{σν} - ∂_ν S^ρ_{ρσ})`. It holds the second derivatives of `φ`
and the derivatives of the metric and its inverse. -/
lemma deriv_part_conformalShift {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (hφ : φ x ≠ 0)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x) (hφD : DifferentiableAt ℝ φ x)
    (σ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d,
        (∂_ ρ (fun y => conformalShift C φ y ρ σ ν) x
          - ∂_ ν (fun y => conformalShift C φ y ρ ρ σ) x)) =
      ((∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2
        - (d : ℝ) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2))
      - (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
      + (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
      - C.gComp x σ ν *
          ((∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
              ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)))
      + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
          C.gComp x ρ σ * (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))) := by
  rw [Finset.sum_sub_distrib,
    sum_deriv_conformalShift_first C φ x hφ hgD hgd h2 hφD σ ν,
    sum_deriv_conformalShift_second C φ x hx hφ hgD hgd h2 hφD σ ν]
  ring

/-!

## C. The general conformal Ricci tensor

With the connection of `φ² g` written as that of `g` plus the shift, the trace formula splits the
Ricci components into four parts: those of `g`, the derivative part, the cross part and the
quadratic part. Substituting the closed forms of the three shift parts evaluates the Ricci tensor
of `φ² g` in terms of the conformal factor, the metric and the derivatives of both.

-/

/-- The conformal connection shift is differentiable wherever its ingredients are. -/
lemma conformalShift_differentiableAt {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hφ : φ x ≠ 0)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x) (hφD : DifferentiableAt ℝ φ x)
    (k i j : Fin 1 ⊕ Fin d) : DifferentiableAt ℝ (fun y => conformalShift C φ y k i j) x := by
  have hne : ∀ᶠ y in nhds x, φ y ≠ 0 := hφD.continuousAt.eventually_ne hφ
  have hsp : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y / φ y) x := fun a => by fun_prop
  have hif : ∀ (P : Prop) [Decidable P] (a : Fin 1 ⊕ Fin d),
      DifferentiableAt ℝ (fun y => if P then ∂_ a φ y / φ y else 0) x := by
    intro P _ a
    by_cases hP : P
    · simpa only [hP, ite_true] using hsp a
    · simpa only [hP, ite_false] using differentiableAt_const (0 : ℝ)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ l : Fin 1 ⊕ Fin d, C.ginvComp y k l * (∂_ l φ y / φ y)) x :=
    DifferentiableAt.fun_sum fun l _ => (hgd k l).mul (hsp l)
  simp only [conformalShift]
  exact ((hif (k = j) i).add (hif (k = i) j)).sub ((hgD i j).mul hsum)

/-- The connection of `φ² g` is that of `g` plus the shift, so the derivative of a component of
the conformal connection splits into the derivative of the component of `g` and the derivative of
the shift. -/
lemma deriv_christoffel_conformal_sq_shift {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (μ k i j : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y => (conformal C (fun z => φ z ^ 2)).christoffel y k i j) x =
      ∂_ μ (fun y => C.christoffel y k i j) x
        + ∂_ μ (fun y => conformalShift C φ y k i j) x := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x :=
    fun a b => (hgC2 a b).differentiableAt (by norm_num)
  have hφD : DifferentiableAt ℝ φ x := hc2.differentiableAt (by norm_num)
  have h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x :=
    fun a => SpaceTime.differentiableAt_deriv a hc2
  have hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x :=
    fun a b => C.ginvComp_differentiableAt hdom hgD a b
  have hne : ∀ᶠ y in nhds x, φ y ≠ 0 := hφD.continuousAt.eventually_ne hφ
  have hφDn : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ y :=
    (hc2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hgDn : ∀ᶠ y in nhds x, ∀ a b, DifferentiableAt ℝ (fun z => C.gComp z a b) y :=
    (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (hgC2 a b).eventually (by norm_num)).mono fun y hy a b =>
      (hy a b).differentiableAt (by norm_num)
  rw [show ∂_ μ (fun y => (conformal C (fun z => φ z ^ 2)).christoffel y k i j) x
      = ∂_ μ (fun y => C.christoffel y k i j + conformalShift C φ y k i j) x from
    SpaceTime.deriv_eq_of_eventuallyEq μ (by
      filter_upwards [hdom, hne, hgDn, hφDn] with y hy hny hgDy hφDy
      exact christoffel_conformal_sq_shift C φ y hy hny hφDy hgDy k i j),
    SpaceTime.deriv_add_apply μ (C.christoffel_differentiableAt hdom hgC2 k i j)
      (conformalShift_differentiableAt C φ x hφ hgD hgd h2 hφD k i j)]

/-- The product of two components of the conformal connection `Γ(φ² g) = Γ(g) + S`: expanding
both products leaves the product of the components of `g`, the two cross terms and the product of
the shifts. -/
lemma christoffel_conformal_sq_mul {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) (hφ : φ x ≠ 0) (hφD : DifferentiableAt ℝ φ x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (ρ l ν σ : Fin 1 ⊕ Fin d) :
    (conformal C (fun z => φ z ^ 2)).christoffel x ρ ρ l *
        (conformal C (fun z => φ z ^ 2)).christoffel x l ν σ
      - (conformal C (fun z => φ z ^ 2)).christoffel x ρ ν l *
        (conformal C (fun z => φ z ^ 2)).christoffel x l ρ σ
    = (C.christoffel x ρ ρ l * C.christoffel x l ν σ
        - C.christoffel x ρ ν l * C.christoffel x l ρ σ)
      + (C.christoffel x ρ ρ l * conformalShift C φ x l ν σ
          + conformalShift C φ x ρ ρ l * C.christoffel x l ν σ
          - C.christoffel x ρ ν l * conformalShift C φ x l ρ σ
          - conformalShift C φ x ρ ν l * C.christoffel x l ρ σ)
      + (conformalShift C φ x ρ ρ l * conformalShift C φ x l ν σ
          - conformalShift C φ x ρ ν l * conformalShift C φ x l ρ σ) := by
  simp only [christoffel_conformal_sq_shift C φ x hx hφ hφD hgD]
  ring

/-- The Ricci contribution of a fixed outer index for `φ² g`: the derivative part and the product
part of the shift at the outer index `ρ` add up to the corresponding parts of the Ricci tensor of
`g` plus the derivative and product parts of the shift. -/
lemma ricci_pair_conformal_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (ρ ν σ : Fin 1 ⊕ Fin d) :
    (∂_ ρ (fun y => (conformal C (fun z => φ z ^ 2)).christoffel y ρ ν σ) x
        - ∂_ ν (fun y => (conformal C (fun z => φ z ^ 2)).christoffel y ρ ρ σ) x)
      + ∑ l : Fin 1 ⊕ Fin d,
          ((conformal C (fun z => φ z ^ 2)).christoffel x ρ ρ l *
              (conformal C (fun z => φ z ^ 2)).christoffel x l ν σ
            - (conformal C (fun z => φ z ^ 2)).christoffel x ρ ν l *
              (conformal C (fun z => φ z ^ 2)).christoffel x l ρ σ)
    = ((∂_ ρ (fun y => C.christoffel y ρ ν σ) x
          - ∂_ ν (fun y => C.christoffel y ρ ρ σ) x)
        + ∑ l : Fin 1 ⊕ Fin d,
            (C.christoffel x ρ ρ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l ρ σ))
      + (∂_ ρ (fun y => conformalShift C φ y ρ ν σ) x
          - ∂_ ν (fun y => conformalShift C φ y ρ ρ σ) x)
      + (∑ l : Fin 1 ⊕ Fin d,
          (C.christoffel x ρ ρ l * conformalShift C φ x l ν σ
            + conformalShift C φ x ρ ρ l * C.christoffel x l ν σ
            - C.christoffel x ρ ν l * conformalShift C φ x l ρ σ
            - conformalShift C φ x ρ ν l * C.christoffel x l ρ σ))
      + (∑ l : Fin 1 ⊕ Fin d,
          (conformalShift C φ x ρ ρ l * conformalShift C φ x l ν σ
            - conformalShift C φ x ρ ν l * conformalShift C φ x l ρ σ)) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hφD : DifferentiableAt ℝ φ x := hc2.differentiableAt (by norm_num)
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x :=
    fun a b => (hgC2 a b).differentiableAt (by norm_num)
  rw [deriv_christoffel_conformal_sq_shift C φ x hdom hgC2 hφ hc2 ρ ρ ν σ,
    deriv_christoffel_conformal_sq_shift C φ x hdom hgC2 hφ hc2 ν ρ ρ σ,
    Finset.sum_congr rfl (fun l _ => christoffel_conformal_sq_mul C φ x hx hφ hφD hgD ρ l ν σ)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The Ricci tensor of `φ² g` is that of `g` plus the derivative, cross and quadratic parts of
the conformal connection shift:
`Ric_{σν}(φ² g) = Ric_{σν}(g) + ∑_ρ (∂_ρ S^ρ_{σν} - ∂_ν S^ρ_{ρσ})
+ ∑_{ρl} (S^ρ_{ρl} S^l_{νσ} - S^ρ_{νl} S^l_{ρσ})` together with the terms linear in the shift. -/
lemma ricciComp_conformal_sq_general {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν =
      C.ricciComp x σ ν
        + (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ (fun y => conformalShift C φ y ρ σ ν) x
            - ∂_ ν (fun y => conformalShift C φ y ρ ρ σ) x))
        + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            (C.christoffel x ρ ρ l * conformalShift C φ x l ν σ
              + conformalShift C φ x ρ ρ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * conformalShift C φ x l ρ σ
              - conformalShift C φ x ρ ν l * C.christoffel x l ρ σ))
        + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            (conformalShift C φ x ρ ρ l * conformalShift C φ x l ν σ
              - conformalShift C φ x ρ ν l * conformalShift C φ x l ρ σ)) := by
  have hF := fun ρ => ricci_pair_conformal_sq C φ x hdom hgC2 hφ hc2 ρ ν σ
  have hD : (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ (fun y => conformalShift C φ y ρ ν σ) x
        - ∂_ ν (fun y => conformalShift C φ y ρ ρ σ) x))
      = ∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ (fun y => conformalShift C φ y ρ σ ν) x
        - ∂_ ν (fun y => conformalShift C φ y ρ ρ σ) x) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [SpaceTime.deriv_eq_of_eventuallyEq ρ
      (Filter.Eventually.of_forall fun y => shift_symm C φ y ρ ν σ)]
  rw [CoordinateMetric.ricciComp_formula]
  rw [Finset.sum_congr rfl (fun ρ _ => hF ρ)]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  rw [hD, ← CoordinateMetric.ricciComp_formula]

/-- The general conformal Ricci tensor: the Ricci components of `φ² g` in terms of the conformal
factor, the metric, and the first and second derivatives of both. -/
lemma ricciComp_conformal_sq_closed {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν =
      C.ricciComp x σ ν
        + (((∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2
              - (d : ℝ) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2))
            - (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
            - C.gComp x σ ν *
                ((∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
                    ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
                  + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                      ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
                C.gComp x ρ σ * (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))))
        + (((d : ℝ) - 1) * (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * C.christoffel x l ν σ)
            - C.gComp x ν σ * (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
                C.christoffel x ρ ρ l * (∑ m : Fin 1 ⊕ Fin d,
                  C.ginvComp x l m * (∂_ m φ x / φ x)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ ν l *
                C.gComp x ρ σ * (∑ m : Fin 1 ⊕ Fin d,
                  C.ginvComp x l m * (∂_ m φ x / φ x)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.gComp x ν l *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
                C.christoffel x l ρ σ))
        + (((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
            - ((d : ℝ) - 1) * C.gComp x σ ν * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x :=
    fun a b => (hgC2 a b).differentiableAt (by norm_num)
  have hφD : DifferentiableAt ℝ φ x := hc2.differentiableAt (by norm_num)
  have h2 : ∀ a, DifferentiableAt ℝ (fun y => ∂_ a φ y) x :=
    fun a => SpaceTime.differentiableAt_deriv a hc2
  have hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x :=
    fun a b => C.ginvComp_differentiableAt hdom hgD a b
  rw [ricciComp_conformal_sq_general C φ x hdom hgC2 hφ hc2 σ ν,
    deriv_part_conformalShift C φ x hx hφ hgD hgd h2 hφD σ ν,
    sum_shift_cross C φ x hx ν σ, sum_shift_sq C φ x hx σ ν]
  ring

/-- The contraction of the inverse metric with the second derivative of `φ` over `φ`, split into
its two parts: term by term `g^{ρl} (∂_ρ∂_l φ φ - ∂_l φ ∂_ρ φ) / φ²` is
`g^{ρl} ∂_ρ∂_l φ / φ - g^{ρl} ∂_ρ φ ∂_l φ / φ²`, so the contraction is the d'Alembertian over `φ`
minus the contracted gradient over `φ²`. -/
lemma sum_ginvComp_secondDeriv_div {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
        ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2))
      = (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
          C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x) / φ x
        - (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
            C.ginvComp x ρ l * ∂_ ρ φ x * ∂_ l φ x) / φ x ^ 2 := by
  have hterm : ∀ (ρ l : Fin 1 ⊕ Fin d),
      C.ginvComp x ρ l *
          ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)
        = C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x / φ x
          - C.ginvComp x ρ l * ∂_ ρ φ x * ∂_ l φ x / φ x ^ 2 := by
    intro ρ l
    field_simp
  rw [Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun l _ => hterm ρ l))]
  simp only [Finset.sum_sub_distrib, Finset.sum_div]

/-- The contracted gradient against itself: `∑_ρ ∂_ρ φ / φ (∑_m g^{ρm} ∂_m φ / φ)` is the
contracted gradient over `φ²`, the inverse metric being symmetric. -/
lemma sum_grad_mul_ginvGrad {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ φ x / φ x *
        ∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))
      = (∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
          C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2 := by
  have hstep : (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ φ x / φ x *
        ∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))
      = ∑ ρ : Fin 1 ⊕ Fin d, ∑ m : Fin 1 ⊕ Fin d,
          C.ginvComp x ρ m * ∂_ ρ φ x * ∂_ m φ x / φ x ^ 2 := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  rw [hstep]
  simp only [Finset.sum_div]

/-- The Hessian form of the conformal Ricci tensor in `d + 1` dimensions, for a base metric that is
constant near the point: the connection and the derivatives of the metric vanish, leaving the
covariant Hessian, the d'Alembertian and the square of the gradient of `φ`, with the number
`n = d + 1` of coordinates in the coefficients,
`Ric_{σν}(φ² g) = Ric_{σν}(g) - (n - 2) ∇_σ∇_ν φ / φ + 2 (n - 2) ∂_σ φ ∂_ν φ / φ² - g_{σν} □φ / φ
- (n - 3) g_{σν} |∂φ|² / φ²`. In four dimensions this is the classical
`- 2 ∇_σ∇_ν φ / φ + 4 ∂_σ φ ∂_ν φ / φ² - g_{σν} □φ / φ - g_{σν} |∂φ|² / φ²`. -/
lemma ricciComp_conformal_sq_hessian_of_const {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x) (hg : ∀ᶠ y in nhds x, C.g y = C.g x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν =
      C.ricciComp x σ ν
        - ((d : ℝ) - 1) * (C.covariantHessian φ x σ ν / φ x)
        + 2 * ((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
        - C.gComp x σ ν * (C.covariantDalembertian φ x / φ x)
        - ((d : ℝ) - 2) * C.gComp x σ ν *
            ((∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
            C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hφ2 : φ x ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  have hev : ∀ (a b : Fin 1 ⊕ Fin d),
      (fun y => C.gComp y a b) =ᶠ[nhds x] fun _ => C.gComp x a b := fun a b =>
    Filter.Eventually.mono hg fun y hy => by simp only [CoordinateMetric.gComp, hy]
  have hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x := fun a b =>
    (contDiffAt_const (c := C.gComp x a b)).congr_of_eventuallyEq (hev a b)
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x := fun a b =>
    (differentiableAt_const (c := C.gComp x a b)).congr_of_eventuallyEq (hev a b)
  have hgD0 : ∀ (m a b : Fin 1 ⊕ Fin d), ∂_ m (fun y => C.gComp y a b) x = 0 := by
    intro m a b
    rw [SpaceTime.deriv_eq_of_eventuallyEq m (hev a b)]
    exact SpaceTime.deriv_const_apply m _ x
  have hgd0 : ∀ (m k l : Fin 1 ⊕ Fin d), ∂_ m (fun y => C.ginvComp y k l) x = 0 := by
    intro m k l
    rw [C.deriv_ginvComp hdom hgD m k l]
    simp only [hgD0, mul_zero, Finset.sum_const_zero, neg_zero]
  have hΓ : ∀ (k i j : Fin 1 ⊕ Fin d), C.christoffel x k i j = 0 := fun k i j =>
    C.christoffel_const x hg k i j
  have hdsym : ∀ (i j : Fin 1 ⊕ Fin d),
      (∂_ i (fun y => ∂_ j φ y) x * φ x - ∂_ j φ x * ∂_ i φ x) / φ x ^ 2
        = (∂_ j (fun y => ∂_ i φ y) x * φ x - ∂_ i φ x * ∂_ j φ x) / φ x ^ 2 := by
    intro i j
    rw [SpaceTime.deriv_commute_apply i j hc2]
    ring
  rw [ricciComp_conformal_sq_closed C φ x hdom hgC2 hφ hc2 σ ν]
  simp only [hgD0, hgd0, hΓ, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero]
  rw [covariantHessian_const C φ x hg, covariantDalembertian_const C φ x hg,
    sum_ginvComp_secondDeriv_div C φ x]
  rw [hdsym ν σ]
  rw [sum_grad_mul_ginvGrad C φ x]
  field_simp
  ring

/-- The summand of the trace of `φ² g` over a constant metric: the inverse conformal metric
`φ^{-2} g^{σν}` times the Hessian form of the Ricci components is a sum of four terms, each a power
of `φ` times `g^{σν}` contracted with a Hessian, a gradient product, the metric or the squared
gradient. -/
lemma ricciScalar_term_conformal_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hφ : φ x ≠ 0) (σ ν : Fin 1 ⊕ Fin d) :
    (φ x ^ 2)⁻¹ * C.ginvComp x σ ν *
        (0 - ((d : ℝ) - 1) * (C.covariantHessian φ x σ ν / φ x)
          + 2 * ((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
          - C.gComp x σ ν * (C.covariantDalembertian φ x / φ x)
          - ((d : ℝ) - 2) * C.gComp x σ ν *
              ((∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
                C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2))
      = - ((d : ℝ) - 1) / φ x ^ 3 * (C.ginvComp x σ ν * C.covariantHessian φ x σ ν)
        + 2 * ((d : ℝ) - 1) / φ x ^ 4 *
            (C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x))
        - C.covariantDalembertian φ x / φ x ^ 3 *
            (C.ginvComp x σ ν * C.gComp x σ ν)
        - ((d : ℝ) - 2) / φ x ^ 4 * (C.ginvComp x σ ν * C.gComp x σ ν) *
            (∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
              C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) := by
  field_simp
  ring

/-- The scalar curvature of `φ² g` in `d + 1` dimensions for a base metric that is constant near
the point: tracing the Hessian form leaves `R(φ² g) = -2 d □φ / φ³ + d (3 - d) |∂φ|² / φ⁴`. The
`d` in the coefficient of `□φ` is the trace of the identity, `1 + d` from the inverse metric less
one from the Hessian, and the `|∂φ|²` terms combine to `d (3 - d)`, which vanishes exactly in four
dimensions: at `d = 3` this is the Einstein–Fokker identity `R(φ² g) = -6 □φ / φ³`. -/
lemma ricciScalar_conformal_sq_of_const {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x) (hg : ∀ᶠ y in nhds x, C.g y = C.g x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) :
    (conformal C (fun y => φ y ^ 2)).ricciScalar x =
      - 2 * (d : ℝ) * C.covariantDalembertian φ x / φ x ^ 3
        + ((d : ℝ) * (3 - (d : ℝ))) *
            ((∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
              C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 4) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hφ3 : φ x ^ 3 ≠ 0 := pow_ne_zero 3 hφ
  have hφ4 : φ x ^ 4 ≠ 0 := pow_ne_zero 4 hφ
  have hHess : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
      C.ginvComp x σ ν * C.covariantHessian φ x σ ν) = C.covariantDalembertian φ x := rfl
  have hGrad : (∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
      C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) = ∑ σ : Fin 1 ⊕ Fin d,
        ∑ ν : Fin 1 ⊕ Fin d, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x) :=
    (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring).symm
  rw [CoordinateMetric.ricciScalar_def]
  simp only [conformal_ginvComp, ricciComp_conformal_sq_hessian_of_const C φ x hdom hg hφ hc2,
    C.ricciComp_const x hg]
  have e1 : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
      - ((d : ℝ) - 1) / φ x ^ 3 * (C.ginvComp x σ ν * C.covariantHessian φ x σ ν))
      = - ((d : ℝ) - 1) / φ x ^ 3 * C.covariantDalembertian φ x := by
    rw [← hHess]
    simp only [Finset.mul_sum]
  have e2 : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
      2 * ((d : ℝ) - 1) / φ x ^ 4 * (C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)))
      = 2 * ((d : ℝ) - 1) / φ x ^ 4 * (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) := by
    simp only [Finset.mul_sum]
  have e3 : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
      C.covariantDalembertian φ x / φ x ^ 3 * (C.ginvComp x σ ν * C.gComp x σ ν))
      = C.covariantDalembertian φ x / φ x ^ 3 *
          (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * C.gComp x σ ν) := by
    simp only [Finset.mul_sum]
  have e4 : (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
      ((d : ℝ) - 2) / φ x ^ 4 * (C.ginvComp x σ ν * C.gComp x σ ν) *
        (∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
          C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x))
      = ((d : ℝ) - 2) / φ x ^ 4 *
          (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * C.gComp x σ ν) *
          (∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
            C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ =>
    Finset.sum_congr rfl (fun ν _ => ricciScalar_term_conformal_sq C φ x hφ σ ν))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3, e4, C.sum_ginvComp_mul_gComp hx, hGrad]
  field_simp
  ring

/-- The Einstein tensor of `φ² g` in Hessian form in `d + 1` dimensions, for a base metric constant
near the point: half the conformal Ricci scalar cancels most of the `g_{σν}` terms, leaving
`G_{σν} = - (n - 2) ∇_σ∇_ν φ / φ + 2 (n - 2) ∂_σ φ ∂_ ν φ / φ² + (n - 2) g_{σν} □φ / φ
+ (n - 2)(n - 5) / 2 g_{σν} |∂φ|² / φ²` for `n = d + 1`. -/
lemma einsteinComp_conformal_sq_of_const {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x) (hg : ∀ᶠ y in nhds x, C.g y = C.g x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).einsteinComp x σ ν =
      - ((d : ℝ) - 1) * (C.covariantHessian φ x σ ν / φ x)
        + 2 * ((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
        + ((d : ℝ) - 1) * (C.gComp x σ ν * (C.covariantDalembertian φ x / φ x))
        + (((d : ℝ) - 1) * ((d : ℝ) - 4) / 2) * C.gComp x σ ν *
            ((∑ μ : Fin 1 ⊕ Fin d, ∑ τ : Fin 1 ⊕ Fin d,
            C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2) := by
  have hφ3 : φ x ^ 3 ≠ 0 := pow_ne_zero 3 hφ
  rw [CoordinateMetric.einsteinComp_def,
    ricciComp_conformal_sq_hessian_of_const C φ x hdom hg hφ hc2 σ ν,
    ricciScalar_conformal_sq_of_const C φ x hdom hg hφ hc2]
  simp only [conformal_gComp, C.ricciComp_const x hg]
  field_simp
  ring
/-!

## D. The conformally flat case from the constant-metric form

The flat metric is constant, so the formulas of sections B and C — which ask only that the base
metric be constant near the point — give the conformally flat case with no further computation. The
only rewrites needed are the Ricci tensor of `η`, which vanishes, `□φ` written as the flat
`minkowskiDalembertian`, and the covariant Hessian of the flat metric written as the second partial
derivatives.

-/

/-- The Ricci components of the conformally flat metric `φ² η`:
`Ric_{σν} = -2 (φ ∂_σ∂_ν φ - 2 ∂_σ φ ∂_ν φ) / φ² - η_{σν} (φ □φ + η^{μτ}∂_μ φ ∂_τ φ) / φ²`. This
is the constant-metric form with the flat metric, whose Ricci tensor vanishes and whose covariant
Hessian is the matrix of second partial derivatives. -/
lemma ricciComp_minkowski_conformal_sq (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin 3) :
    (conformal (CoordinateMetric.minkowski 3) (fun z => φ z ^ 2)).ricciComp x σ ν =
      (-(2 : ℝ) * (φ x * ∂_ σ (fun y => ∂_ ν φ y) x - 2 * ∂_ σ φ x * ∂_ ν φ x)
        - (CoordinateMetric.minkowski 3).gComp x σ ν *
            (φ x * minkowskiDalembertian φ x
              + ∑ μ : Fin 1 ⊕ Fin 3, ∑ τ : Fin 1 ⊕ Fin 3,
                  (CoordinateMetric.minkowski 3).ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x))
        / φ x ^ 2 := by
  have hg : ∀ᶠ y in nhds x,
      (CoordinateMetric.minkowski 3).g y = (CoordinateMetric.minkowski 3).g x :=
    Filter.Eventually.of_forall (minkowski_g_eq x)
  have hdom : (CoordinateMetric.minkowski 3).domain ∈ nhds x := by
    rw [minkowski_domain]
    exact Filter.univ_mem
  rw [ricciComp_conformal_sq_hessian_of_const (CoordinateMetric.minkowski 3) φ x hdom hg hφ hc2
      σ ν,
    CoordinateMetric.ricciComp_const _ x hg,
    covariantHessian_const (CoordinateMetric.minkowski 3) φ x hg σ ν,
    ← minkowskiDalembertian_eq_covariantDalembertian φ x]
  field_simp
  ring

/-- The Ricci components of `φ² η` in Hessian form, with the covariant Hessian `∇_σ∇_ν φ` of the
conformal factor in place of its second partials: the flat case of
`ricciComp_conformal_sq_hessian_of_const`. -/
lemma ricciComp_minkowski_conformal_sq_hessian (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin 3) :
    (conformal (CoordinateMetric.minkowski 3) (fun z => φ z ^ 2)).ricciComp x σ ν =
      -2 * ((CoordinateMetric.minkowski 3).covariantHessian φ x σ ν / φ x)
        + 4 * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
        - (CoordinateMetric.minkowski 3).gComp x σ ν * (minkowskiDalembertian φ x / φ x)
        - (CoordinateMetric.minkowski 3).gComp x σ ν *
            ((∑ μ : Fin 1 ⊕ Fin 3, ∑ τ : Fin 1 ⊕ Fin 3,
              (CoordinateMetric.minkowski 3).ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2) := by
  have hg : ∀ᶠ y in nhds x,
      (CoordinateMetric.minkowski 3).g y = (CoordinateMetric.minkowski 3).g x :=
    Filter.Eventually.of_forall (minkowski_g_eq x)
  have hdom : (CoordinateMetric.minkowski 3).domain ∈ nhds x := by
    rw [minkowski_domain]
    exact Filter.univ_mem
  rw [ricciComp_conformal_sq_hessian_of_const (CoordinateMetric.minkowski 3) φ x hdom hg hφ hc2
      σ ν,
    CoordinateMetric.ricciComp_const _ x hg,
    ← minkowskiDalembertian_eq_covariantDalembertian φ x]
  ring

/-- The Einstein–Fokker identity: the scalar curvature of `φ² η` is `R = -6 □φ / φ³`, the flat case
of `ricciScalar_conformal_sq_of_const`, in which the coefficient `d (3 - d)` of the gradient term
vanishes. -/
lemma ricciScalar_minkowski_conformal_sq (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) :
    (conformal (CoordinateMetric.minkowski 3) (fun z => φ z ^ 2)).ricciScalar x =
      -6 * minkowskiDalembertian φ x / φ x ^ 3 := by
  have hg : ∀ᶠ y in nhds x,
      (CoordinateMetric.minkowski 3).g y = (CoordinateMetric.minkowski 3).g x :=
    Filter.Eventually.of_forall (minkowski_g_eq x)
  have hdom : (CoordinateMetric.minkowski 3).domain ∈ nhds x := by
    rw [minkowski_domain]
    exact Filter.univ_mem
  rw [ricciScalar_conformal_sq_of_const (CoordinateMetric.minkowski 3) φ x hdom hg hφ hc2,
    ← minkowskiDalembertian_eq_covariantDalembertian φ x]
  ring

/-- The Einstein tensor of `φ² η` in Hessian form, half the Ricci scalar cancelling most of the
`η_{σν}` terms: the flat case of `einsteinComp_conformal_sq_of_const`. -/
lemma einsteinComp_minkowski_conformal_sq (φ : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin 3) :
    (conformal (CoordinateMetric.minkowski 3) (fun z => φ z ^ 2)).einsteinComp x σ ν =
      -2 * ((CoordinateMetric.minkowski 3).covariantHessian φ x σ ν / φ x)
        + 4 * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
        + 2 * ((CoordinateMetric.minkowski 3).gComp x σ ν * (minkowskiDalembertian φ x / φ x))
        - (CoordinateMetric.minkowski 3).gComp x σ ν *
            ((∑ μ : Fin 1 ⊕ Fin 3, ∑ τ : Fin 1 ⊕ Fin 3,
              (CoordinateMetric.minkowski 3).ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2) := by
  have hg : ∀ᶠ y in nhds x,
      (CoordinateMetric.minkowski 3).g y = (CoordinateMetric.minkowski 3).g x :=
    Filter.Eventually.of_forall (minkowski_g_eq x)
  have hdom : (CoordinateMetric.minkowski 3).domain ∈ nhds x := by
    rw [minkowski_domain]
    exact Filter.univ_mem
  rw [einsteinComp_conformal_sq_of_const (CoordinateMetric.minkowski 3) φ x hdom hg hφ hc2 σ ν,
    ← minkowskiDalembertian_eq_covariantDalembertian φ x]
  ring

end Metrics.Conformal

end GeneralRelativity
