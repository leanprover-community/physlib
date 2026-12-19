/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!

# Coordinate partial derivatives

Coordinate-axis partial derivatives `coordDeriv μ f x` on `Fin n → ℝ`, with algebraic and
regularity API and Schwarz mixed-derivative symmetry.

## i. Overview

On a coordinate chart `Fin n → ℝ`, `CoordinateCurvature.coordDeriv μ f x` is Mathlib's line
derivative `lineDeriv ℝ f x (Pi.single μ 1)`: the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. This module supplies the slice form of that derivative,
linearity, the quotient rule, neighbourhood congruence, `C³ → C²` regularity of coordinate
derivatives and Schwarz symmetry.

## ii. Key results

- `CoordinateCurvature.coordDeriv` : coordinate partial derivative `∂_μ f(x)`, Mathlib's line
  derivative along the coordinate direction `Pi.single μ 1`.
- `CoordinateCurvature.coordDerivSecond` : second coordinate derivative along one axis.
- `CoordinateCurvature.coordLaplacian` : coordinate Laplacian, the sum of second coordinate
  derivatives.
- `CoordinateCurvature.coordDeriv_eq_deriv_update` : the coordinate derivative as the derivative
  of the single-variable slice.
- `CoordinateCurvature.coordDeriv_eq_fderiv` : directional Fréchet-derivative form.
- `CoordinateCurvature.coordDeriv_congr_nhds` : agreement on a neighbourhood.
- `CoordinateCurvature.coordDeriv_comm` : Schwarz mixed-derivative symmetry.
- `CoordinateCurvature.contDiffAt_coordDeriv` : a `C³` field has `C²` coordinate derivatives.
- `CoordinateCurvature.coordDeriv_differentiableAt` : a `C²` field has differentiable coordinate
  derivatives.
- `CoordinateCurvature.hasDerivAt_sin_sq` : the derivative of the trigonometric slice
  `t ↦ sin² t`.
- `CoordinateCurvature.coordDeriv_add`, `CoordinateCurvature.coordDeriv_mul`,
  `CoordinateCurvature.coordDeriv_div`, `CoordinateCurvature.coordDeriv_neg` : the
  algebraic rules.

## iii. Table of contents

- A. Coordinate partial derivatives and derivative API

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=57). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity.CoordinateCurvature

/-!

## A. Coordinate partial derivatives and derivative API

Coordinate partial derivatives along basis axes `μ : Fin n` evaluate directional derivatives
`∂_μ f(x)` and preserve `C³ → C²` regularity and mixed-derivative symmetry.

-/

/-- The partial derivative of a scalar field along a coordinate axis: Mathlib's line derivative
along the coordinate direction `Pi.single μ 1`, i.e. the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. -/
noncomputable def coordDeriv {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  lineDeriv ℝ f x (Pi.single μ 1)

/-- The second coordinate derivative along axis `μ`: the coordinate derivative of
`coordDeriv μ f`. -/
noncomputable def coordDerivSecond {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  coordDeriv μ (coordDeriv μ f) x

/-- The coordinate Laplacian, the sum of the second coordinate derivatives over all axes. -/
noncomputable def coordLaplacian {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, coordDerivSecond μ f x

/-- The second coordinate derivative written as a nested coordinate derivative. -/
lemma coordDerivSecond_apply {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDerivSecond μ f x = coordDeriv μ (coordDeriv μ f) x := rfl

/-- The coordinate Laplacian written as a finite sum of second coordinate derivatives. -/
lemma coordLaplacian_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordLaplacian f x = ∑ μ : Fin n, coordDerivSecond μ f x := rfl

/-- The coordinate derivative is the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. -/
lemma coordDeriv_eq_deriv_update {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv μ f x = deriv (fun s : ℝ => f (Function.update x μ s)) (x μ) := by
  have hupd : ∀ s : ℝ,
      Function.update x μ s = x + (s - x μ) • (Pi.single μ (1 : ℝ) : Fin n → ℝ) := by
    intro s
    ext k
    by_cases hk : k = μ <;> simp [Function.update, hk]
  rw [coordDeriv, lineDeriv]
  simp only [hupd]
  simpa using (deriv_comp_sub_const
    (fun t : ℝ => f (x + t • (Pi.single μ (1 : ℝ) : Fin n → ℝ))) (x μ) (x μ)).symm

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` has derivative `d` at `x μ`, then
`coordDeriv μ f x = d`. -/
lemma coordDeriv_of_hasDerivAt {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d := by
  rw [coordDeriv_eq_deriv_update, h.deriv]

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` is constant, then `coordDeriv μ f x`
vanishes. -/
lemma coordDeriv_const_slice {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) :
    coordDeriv μ f x = 0 := by
  rw [coordDeriv_eq_deriv_update, funext h]
  simp

/-- The coordinate partial derivative of a constant field vanishes. -/
lemma coordDeriv_const {n : ℕ} (μ : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun _ => c) x = 0 := by
  rw [coordDeriv_eq_deriv_update]
  simp

/-- `coordDeriv` depends only on the pointwise values of the field. -/
lemma coordDeriv_congr {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (h : ∀ y, f y = g y) : coordDeriv μ f x = coordDeriv μ g x := by
  rw [coordDeriv_eq_deriv_update, coordDeriv_eq_deriv_update]
  exact congrArg (fun F => deriv F (x μ)) (funext fun s => h _)

/-- `coordDeriv` along `μ` equals the ordinary derivative of the slice, once the
slice is rewritten to a single-variable function `g`. -/
lemma coordDeriv_eq_of_slice_eq {n : ℕ} {μ : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {g : ℝ → ℝ} (h : (fun s => f (Function.update x μ s)) = g) :
    coordDeriv μ f x = deriv g (x μ) := by
  rw [coordDeriv_eq_deriv_update, h]

/-- Agreement of partial derivatives for locally equal functions on a neighborhood of `x`. -/
lemma coordDeriv_congr_nhds {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x :=
  hfg.lineDeriv_eq

/-- Partial derivative along axis `μ` equals directional Fréchet derivative along
`Pi.single μ 1`. -/
lemma coordDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin n}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv μ f x = fderiv ℝ f x (Pi.single μ 1) :=
  hf.lineDeriv_eq_fderiv

/-- Schwarz symmetry of mixed second coordinate partial derivatives for `ContDiffAt ℝ 2`
fields. -/
lemma coordDeriv_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ ν : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    coordDeriv μ (coordDeriv ν f) x = coordDeriv ν (coordDeriv μ f) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcongr1 : coordDeriv ν f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single ν 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hcongr2 : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x :=
    hdf'.clm_apply (differentiableAt_const _)
  have hdiff2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x :=
    hdf'.clm_apply (differentiableAt_const _)
  change lineDeriv ℝ (coordDeriv ν f) x (Pi.single μ 1) =
    lineDeriv ℝ (coordDeriv μ f) x (Pi.single ν 1)
  rw [hcongr1.lineDeriv_eq, hcongr2.lineDeriv_eq,
    hdiff1.lineDeriv_eq_fderiv, hdiff2.lineDeriv_eq_fderiv]
  have hcl1 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x (Pi.single μ 1)
      = fderiv ℝ (fderiv ℝ f) x (Pi.single μ 1) (Pi.single ν 1) := by
    rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  have hcl2 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x (Pi.single ν 1)
      = fderiv ℝ (fderiv ℝ f) x (Pi.single ν 1) (Pi.single μ 1) := by
    rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  rw [hcl1, hcl2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Linearity of `coordDeriv` under pointwise addition of differentiable coordinate slices. -/
lemma coordDeriv_add {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y + g y) x = coordDeriv μ f x + coordDeriv μ g x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_add hf hg

/-- Linearity of `coordDeriv` under pointwise subtraction of differentiable coordinate slices. -/
lemma coordDeriv_sub {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y - g y) x = coordDeriv μ f x - coordDeriv μ g x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_sub hf hg

/-- Linearity of `coordDeriv` under constant scalar multiplication. -/
lemma coordDeriv_const_mul {n : ℕ} (μ : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ) :
    coordDeriv μ (fun y => c * f y) x = c * coordDeriv μ f x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_const_mul_field c

/-- Linearity of `coordDeriv` over finite `Fin m` sums of differentiable slices. -/
lemma coordDeriv_sum {n m : ℕ} (μ : Fin n) (F : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : ∀ k, DifferentiableAt ℝ (fun s => F k (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => ∑ k : Fin m, F k y) x = ∑ k : Fin m, coordDeriv μ (F k) x := by
  have hs : (fun s => ∑ k : Fin m, F k (Function.update x μ s))
      = ∑ k : Fin m, fun s => F k (Function.update x μ s) := by
    funext s; simp only [Finset.sum_apply]
  simp only [coordDeriv_eq_deriv_update, hs]
  exact deriv_sum fun k _ => hF k

/-- A `C³` scalar field has `C²` coordinate partial derivatives. -/
lemma contDiffAt_coordDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 2 (coordDeriv μ f) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y :=
    (hf.of_le (by norm_num)).eventually (by simp)
  have hcongr : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  have hclm : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y (Pi.single μ 1)) x :=
    hdf'.clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq hcongr

/-- A `C²` scalar field has differentiable coordinate partial derivatives. -/
lemma coordDeriv_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => coordDeriv μ f y) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcongr : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hdf'.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hcongr

/-- The coordinate derivative of a negated field is the negation of its coordinate
derivative. -/
lemma coordDeriv_neg {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun y => -f y) x = -coordDeriv μ f x := by
  rw [coordDeriv_eq_deriv_update, coordDeriv_eq_deriv_update]
  simp

/-- Leibniz rule for `coordDeriv` under pointwise multiplication of differentiable
slices. -/
lemma coordDeriv_mul {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y * g y) x =
      coordDeriv μ f x * g x + f x * coordDeriv μ g x := by
  have hm := hf.hasDerivAt.fun_mul hg.hasDerivAt
  simpa [coordDeriv_eq_deriv_update, Function.update_eq_self] using hm.deriv

/-- Quotient rule for `coordDeriv` under pointwise division of differentiable slices. -/
lemma coordDeriv_div {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) (hg0 : g x ≠ 0) :
    coordDeriv μ (fun y => f y / g y) x =
      (coordDeriv μ f x * g x - f x * coordDeriv μ g x) / g x ^ 2 := by
  have hg' : g (Function.update x μ (x μ)) ≠ 0 := by
    simpa [Function.update_eq_self] using hg0
  simp only [coordDeriv_eq_deriv_update]
  simpa [Function.update_eq_self] using (hf.hasDerivAt.fun_div hg.hasDerivAt hg').deriv

/-- A differentiable field on `ℝⁿ` admits `HasDerivAt` along each coordinate slice, with
derivative `coordDeriv`. -/
lemma hasDerivAt_update_slice {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s => f (Function.update x μ s)) (coordDeriv μ f x) (x μ) := by
  rw [coordDeriv_eq_deriv_update]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x μ) (hasDerivAt_update x μ (x μ))).differentiableAt.hasDerivAt

/-- The derivative of the trigonometric slice `t ↦ sin² t`: `(sin² t)' = 2 sin t cos t`.
This is the identity a coordinate derivative needs when it runs along an angular
direction. -/
lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
  ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv (by ring)

/-- A differentiable field on `ℝⁿ` has differentiable coordinate slices. -/
lemma slice_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ) :=
  (hasDerivAt_update_slice μ hf).differentiableAt

end GeneralRelativity.CoordinateCurvature
