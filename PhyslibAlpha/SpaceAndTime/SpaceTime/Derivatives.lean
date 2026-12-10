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
derivatives of `C²` fields, and local Schwarz symmetry `∂_ μ (∂_ ν f) = ∂_ ν (∂_ μ f)`.

## ii. Key results

- `SpaceTime.deriv_congr_nhds` : agreement of partial derivatives for locally equal scalar fields.
- `SpaceTime.deriv_const_at` : vanishing partial derivative of a constant scalar field.
- `SpaceTime.deriv_add_at`, `SpaceTime.deriv_mul_at`, `SpaceTime.deriv_const_mul_at`,
  `SpaceTime.deriv_neg_at`, `SpaceTime.deriv_sum_at` : pointwise sum, product, constant-multiple,
  negation and finite-sum rules for `SpaceTime.deriv`.
- `SpaceTime.deriv_deriv_add_at` : the same sum rule one derivative higher, for `C²` fields.
- `SpaceTime.deriv_comp_coord`, `SpaceTime.deriv_apply_self` : the chain rule along a single
  coordinate, and the Kronecker delta of a coordinate function.
- `SpaceTime.deriv_differentiableAt` : differentiability of `∂_ μ f` for a locally `C²` field.
- `SpaceTime.deriv_comm_at` : local Schwarz symmetry of mixed second partial derivatives.

## iii. Table of contents

- A. Pointwise and neighborhood rules for spacetime derivatives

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

end SpaceTime
