/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!

# Local spacetime partial derivatives

Pointwise and neighborhood calculus rules for `SpaceTime.deriv` (`∂_ μ`) on `SpaceTime d`,
including local Schwarz symmetry of mixed second partial derivatives for `C²` scalar fields.

## i. Overview

On curved spacetime charts, metric fields are often regular only on an open coordinate domain
rather than globally across all of `SpaceTime d`. This module supplies pointwise and neighborhood
rules for `SpaceTime.deriv` (`∂_ μ`): local congruence on a neighborhood, vanishing on constants,
linearity over addition and finite sums, the product rule, differentiability of first partial
derivatives of `C²` fields, and local Schwarz symmetry `∂_ μ (∂_ ν f) = ∂_ ν (∂_ μ f)`. Section B
records the same facts for the coordinate functions themselves, which are the evaluation
functionals of `SpaceTime d` and so carry their own smoothness.

## ii. Key results

- `SpaceTime.deriv_congr_nhds` : agreement of partial derivatives for locally equal scalar fields.
- `SpaceTime.deriv_const_at` : vanishing partial derivative of a constant scalar field.
- `SpaceTime.deriv_add_at`, `SpaceTime.deriv_mul_at`, `SpaceTime.deriv_const_mul_at`,
  `SpaceTime.deriv_neg_at`, `SpaceTime.deriv_sum_at` : pointwise sum, product, constant-multiple,
  negation and finite-sum rules for `SpaceTime.deriv`.
- `SpaceTime.deriv_deriv_add_at` : the same sum rule one derivative higher, for `C²` fields.
- `SpaceTime.deriv_comp_coord`, `SpaceTime.deriv_apply_self` : the chain rule along a single
  coordinate, and the Kronecker delta of a coordinate function.
- `SpaceTime.deriv_comp_coord_pair` : the two-coordinate chain rule.
- `SpaceTime.deriv_sub_at`, `SpaceTime.deriv_const_mul_at` : the pointwise difference rule and
  scaling by a constant.
- `SpaceTime.deriv_inv_at`, `SpaceTime.deriv_div_at` : the pointwise inverse and quotient rules.
- `SpaceTime.deriv_differentiableAt` : differentiability of `∂_ μ f` for a locally `C²` field.
- `SpaceTime.deriv_comm_at` : local Schwarz symmetry of mixed second partial derivatives.
- `SpaceTime.differentiableAt_coord`, `SpaceTime.contDiff_coord`, `SpaceTime.contDiffAt_coord` :
  every coordinate of a spacetime is differentiable everywhere and smooth to every order.

## iii. Table of contents

- A. Pointwise and neighborhood rules for spacetime derivatives
- B. The coordinates of a spacetime as smooth functions

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.2. [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, Manifolds
  (https://arxiv.org/pdf/gr-qc/9712019#page=30). [ref: Carroll1997]
-/

@[expose] public section

namespace SpaceTime

/-!

## A. Pointwise and neighborhood rules for spacetime derivatives

Local algebraic, regularity, and symmetry properties of `SpaceTime.deriv` (`∂_ μ`) at a spacetime
point.

-/

/-- Two scalar fields that agree in a neighborhood of a spacetime point have equal partial
derivatives there. -/
lemma deriv_congr_nhds {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ}
    {x : SpaceTime d} (hfg : f =ᶠ[nhds x] g) :
    ∂_ μ f x = ∂_ μ g x := by
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq, hfg.fderiv_eq]

/-- The spacetime partial derivative of a constant scalar field vanishes at every point. -/
lemma deriv_const_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) (x : SpaceTime d) :
    ∂_ μ (fun _ : SpaceTime d => c) x = 0 := by
  simp [SpaceTime.deriv_eq]

/-- Pointwise additivity of `SpaceTime.deriv` for differentiable scalar fields. -/
lemma deriv_add_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y + g y) x = ∂_ μ f x + ∂_ μ g x := by
  simp only [SpaceTime.deriv_eq, fderiv_fun_add hf hg, add_apply]

/-- Pointwise Leibniz product rule for `SpaceTime.deriv` on differentiable scalar fields. -/
lemma deriv_mul_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y * g y) x = ∂_ μ f x * g x + f x * ∂_ μ g x := by
  simp only [SpaceTime.deriv_eq, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Pointwise constant-multiple rule for `SpaceTime.deriv` on scalar fields. -/
lemma deriv_const_mul_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : DifferentiableAt ℝ f x) :
    ∂_ μ (fun y => c * f y) x = c * ∂_ μ f x := by
  have h : HasFDerivAt (fun y : SpaceTime d => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [SpaceTime.deriv_eq, h.fderiv, SpaceTime.deriv_eq]
  simp

/-- Pointwise negation rule for `SpaceTime.deriv` on scalar fields. -/
lemma deriv_neg_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → ℝ) (x : SpaceTime d) :
    ∂_ μ (fun y => -f y) x = -∂_ μ f x := by
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq]
  have hfun : (fun y : SpaceTime d => -f y) = -f := rfl
  rw [hfun, fderiv_neg]
  simp

/-- Pointwise linearity of `SpaceTime.deriv` over finite sums of differentiable scalar fields. -/
lemma deriv_sum_at {d : ℕ} {ι : Type*} [Fintype ι] (μ : Fin 1 ⊕ Fin d)
    (F : ι → SpaceTime d → ℝ) {x : SpaceTime d}
    (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    ∂_ μ (fun y => ∑ i, F i y) x = ∑ i, ∂_ μ (F i) x := by
  simp only [SpaceTime.deriv_eq, fderiv_fun_sum (fun i _ => hF i), sum_apply]

/-- Chain rule along a single coordinate: if `φ` has derivative `φ'` at `x ν`, then
`∂_μ (φ ∘ x_ν)` is `φ'` for `μ = ν` and vanishes otherwise. -/
lemma deriv_comp_coord {d : ℕ} (φ : ℝ → ℝ) (φ' : ℝ) (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d)
    (hφ : HasDerivAt φ φ' (x ν)) (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y : SpaceTime d => φ (y ν)) x = φ' * (if μ = ν then 1 else 0) := by
  have hcoord : HasFDerivAt (fun y : SpaceTime d => y ν) (Lorentz.Vector.coordCLM ν) x :=
    (Lorentz.Vector.coordCLM ν).hasFDerivAt
  have h := hφ.hasFDerivAt.comp x hcoord
  have hfderiv : fderiv ℝ (fun y : SpaceTime d => φ (y ν)) x
      = ContinuousLinearMap.toSpanSingleton ℝ φ' ∘SL Lorentz.Vector.coordCLM ν := by
    simpa [Function.comp_def] using h.fderiv
  rw [SpaceTime.deriv_eq, hfderiv]
  have hb : (Lorentz.Vector.coordCLM ν) (Lorentz.Vector.basis μ) =
      if μ = ν then (1 : ℝ) else 0 := by
    rw [Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply]
  simp [hb]

/-- A coordinate function differentiates to the Kronecker delta in its own slot. -/
lemma deriv_apply_self {d : ℕ} (ν μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    ∂_ μ (fun y : SpaceTime d => y ν) x = if μ = ν then 1 else 0 := by
  have h := deriv_comp_coord (fun s : ℝ => s) 1 ν x (hasDerivAt_id (x ν)) μ
  simpa using h

/-- Two-coordinate chain rule: a scalar field that depends on two chart coordinates has partial
derivative the sum of its two one-variable partial derivatives, each supported on the direction of
the coordinate it differentiates. -/
lemma deriv_comp_coord_pair {d : ℕ} (F : ℝ → ℝ → ℝ) (ν ν' : Fin 1 ⊕ Fin d) (x : SpaceTime d)
    (hνν' : ν ≠ ν')
    (hf : DifferentiableAt ℝ (fun y : SpaceTime d => F (y ν) (y ν')) x)
    (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y : SpaceTime d => F (y ν) (y ν')) x =
      (if μ = ν then _root_.deriv (fun s : ℝ => F s (x ν')) (x ν) else 0) +
        (if μ = ν' then _root_.deriv (fun t : ℝ => F (x ν) t) (x ν') else 0) := by
  have hcoord : ∀ t : ℝ, (x + t • Lorentz.Vector.basis μ) ν =
      x ν + t * (if μ = ν then 1 else 0) := by
    intro t
    simp [Lorentz.Vector.basis_apply]
  have hcoord' : ∀ t : ℝ, (x + t • Lorentz.Vector.basis μ) ν' =
      x ν' + t * (if μ = ν' then 1 else 0) := by
    intro t
    simp [Lorentz.Vector.basis_apply]
  have hline : fderiv ℝ (fun y : SpaceTime d => F (y ν) (y ν')) x
        (Lorentz.Vector.basis μ) =
      _root_.deriv (fun t : ℝ =>
        F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) 0 := by
    have hpathD : HasDerivAt (fun t : ℝ => x + t • Lorentz.Vector.basis μ)
        (Lorentz.Vector.basis μ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Lorentz.Vector.basis μ)).const_add x
    have hfx : HasFDerivAt (fun y : SpaceTime d => F (y ν) (y ν'))
        (fderiv ℝ (fun y : SpaceTime d => F (y ν) (y ν')) x)
        (x + (0 : ℝ) • Lorentz.Vector.basis μ) := by
      simpa using hf.hasFDerivAt
    have hline_deriv := (hfx.comp_hasDerivAt 0 hpathD).deriv
    have hfun : ((fun y : SpaceTime d => F (y ν) (y ν')) ∘
        fun t : ℝ => x + t • Lorentz.Vector.basis μ) =
        fun t : ℝ => F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0) := by
      funext t
      simp [hcoord t, hcoord']
    rw [hfun] at hline_deriv
    exact hline_deriv.symm
  rw [SpaceTime.deriv_eq, hline]
  by_cases h1 : μ = ν
  · have h2 : ¬ (μ = ν') := fun h => hνν' (h1.symm.trans h)
    rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    have hfun : (fun t : ℝ =>
        F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) =
        fun t : ℝ => F (x ν + t) (x ν') := by
      funext t
      simp [h1, hνν']
    rw [hfun]
    have hshift : (fun t : ℝ => F (x ν + t) (x ν')) =
        fun t : ℝ => F (t + x ν) (x ν') := by
      funext t
      rw [add_comm]
    rw [hshift]
    simpa using _root_.deriv_comp_add_const (f := fun y : ℝ => F y (x ν'))
      (a := x ν) (x := (0 : ℝ))
  · by_cases h2 : μ = ν'
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      have hfun : (fun t : ℝ =>
          F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) =
          fun t : ℝ => F (x ν) (x ν' + t) := by
        funext t
        simp [h2, Ne.symm hνν']
      rw [hfun]
      have hshift : (fun t : ℝ => F (x ν) (x ν' + t)) =
          fun t : ℝ => F (x ν) (t + x ν') := by
        funext t
        rw [add_comm]
      rw [hshift]
      simpa using _root_.deriv_comp_add_const (f := fun y : ℝ => F (x ν) y)
        (a := x ν') (x := (0 : ℝ))
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      have hfun : (fun t : ℝ =>
          F (x ν + if μ = ν then t else 0) (x ν' + if μ = ν' then t else 0)) =
          fun _ : ℝ => F (x ν) (x ν') := by
        funext t
        simp [h1, h2]
      rw [hfun]
      simp

/-- A scalar field that is `C²` at a spacetime point has differentiable first partial derivatives
there. -/
lemma deriv_differentiableAt {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (∂_ μ f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

/-- Adding two `C²` scalar fields commutes with a repeated partial derivative, `∂_μ ∂_μ (f + g)`,
where the inner sum only holds on a neighbourhood of the point. -/
lemma deriv_deriv_add_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ∂_ μ (∂_ μ (fun y => f y + g y)) x = ∂_ μ (∂_ μ f) x + ∂_ μ (∂_ μ g) x := by
  have hcongr : ∂_ μ (fun y => f y + g y) =ᶠ[nhds x]
      fun y => ∂_ μ f y + ∂_ μ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact deriv_add_at μ (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  rw [deriv_congr_nhds μ hcongr,
    deriv_add_at μ (deriv_differentiableAt μ hf) (deriv_differentiableAt μ hg)]

/-- Local Schwarz symmetry of mixed second spacetime partial derivatives for a locally `C²` scalar
field: `∂_μ ∂_ν f = ∂_ν ∂_μ f`. -/
lemma deriv_comm_at {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : ContDiffAt ℝ 2 f x) :
    ∂_ μ (∂_ ν f) x = ∂_ ν (∂_ μ f) x := by
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∂_ ν f = fun y => fderiv ℝ f y (Lorentz.Vector.basis ν) := rfl
  have h2 : ∂_ μ f = fun y => fderiv ℝ f y (Lorentz.Vector.basis μ) := rfl
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq, h1, h2]
  rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv,
    (hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
  simp only [ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Pointwise difference rule for `SpaceTime.deriv` on differentiable scalar fields. -/
lemma deriv_sub_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y - g y) x = ∂_ μ f x - ∂_ μ g x := by
  have h : (fun y => f y - g y) = fun y => f y + -g y := by
    funext y
    ring
  rw [h, deriv_add_at (μ := μ) (f := f) (g := fun y => -g y) hf hg.neg, SpaceTime.deriv_neg_at]
  ring

/-- Pointwise cube rule for `SpaceTime.deriv`: the derivative of `φ³` is `3 φ² · ∂φ`. -/
lemma deriv_cube_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {φ : SpaceTime d → ℝ} {x : SpaceTime d}
    (hφD : DifferentiableAt ℝ φ x) :
    ∂_ μ (fun y => φ y ^ 3) x = 3 * φ x ^ 2 * ∂_ μ φ x := by
  have hsq : DifferentiableAt ℝ (fun y => φ y * φ y) x := hφD.mul hφD
  have hfun : (fun y => φ y ^ 3) = fun y => φ y * (φ y * φ y) := by
    funext y
    ring
  rw [hfun, deriv_mul_at μ hφD hsq, deriv_mul_at μ hφD hφD]
  ring

/-- Pointwise inverse rule for `SpaceTime.deriv`: the derivative of `φ⁻¹` is `-∂φ · (φ⁻¹)²`,
obtained by differentiating the identity `φ · φ⁻¹ = 1`. -/
lemma deriv_inv_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {φ : SpaceTime d → ℝ} {x : SpaceTime d}
    (hφD : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0) :
    ∂_ μ (fun y => (φ y)⁻¹) x = -∂_ μ φ x * (φ x)⁻¹ * (φ x)⁻¹ := by
  have hinvD : DifferentiableAt ℝ (fun y => (φ y)⁻¹) x := hφD.inv hφ
  have hne : ∀ᶠ y in nhds x, φ y ≠ 0 := hφD.continuousAt.eventually_ne hφ
  have hone : (fun y => φ y * (φ y)⁻¹) =ᶠ[nhds x] fun _ => (1 : ℝ) :=
    hne.mono fun y hy => mul_inv_cancel₀ hy
  have hzero : ∂_ μ (fun y => φ y * (φ y)⁻¹) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds μ hone]
    exact SpaceTime.deriv_const_at μ 1 x
  rw [SpaceTime.deriv_mul_at μ hφD hinvD] at hzero
  field_simp at hzero ⊢
  linarith

/-- Pointwise quotient rule for `SpaceTime.deriv`:
`∂_ μ (f / g) = (∂_ μ f · g - f · ∂_ μ g) / g²` for a nonvanishing denominator. -/
lemma deriv_div_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    ∂_ μ (fun y => f y / g y) x = (∂_ μ f x * g x - f x * ∂_ μ g x) / g x ^ 2 := by
  have hdiv : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by
    funext y
    rw [div_eq_mul_inv]
  rw [hdiv]
  rw [SpaceTime.deriv_mul_at (g := fun y => (g y)⁻¹) μ hf (hg.inv hgx)]
  rw [SpaceTime.deriv_inv_at μ hg hgx]
  rw [div_eq_mul_inv, pow_two]
  field_simp
  ring


/-!

## B. The coordinates of a spacetime as smooth functions

A coordinate is the evaluation functional of the module `SpaceTime d`, which is a continuous linear
map, so its differentiability and its smoothness need no chart and no hypothesis. A chart that
reads its profile and its scales through a coordinate obtains these statements by unfolding its own
coordinate definition, which is such an evaluation by definition.

-/

/-- Every coordinate of a spacetime is differentiable everywhere. -/
lemma differentiableAt_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    DifferentiableAt ℝ (fun y : SpaceTime d => y ν) x :=
  (Lorentz.Vector.coordCLM ν).differentiableAt

/-- Every coordinate of a spacetime is smooth to every order. -/
lemma contDiff_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (n : ℕ) :
    ContDiff ℝ n (fun y : SpaceTime d => y ν) :=
  (Lorentz.Vector.coordCLM ν).contDiff

/-- Every coordinate of a spacetime is smooth to every order at every point. -/
lemma contDiffAt_coord {d : ℕ} (ν : Fin 1 ⊕ Fin d) (n : ℕ) (x : SpaceTime d) :
    ContDiffAt ℝ n (fun y : SpaceTime d => y ν) x :=
  (contDiff_coord ν n).contDiffAt

end SpaceTime
