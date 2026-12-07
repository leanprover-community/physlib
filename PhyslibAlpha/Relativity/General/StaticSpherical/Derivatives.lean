/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.StaticSpherical.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Ring

/-!

# Coordinate derivatives of a static spherically symmetric metric

The coordinate partial derivatives `∂_μ g_{ab}` of the static spherically symmetric metric.

## i. Overview

The Levi-Civita Christoffel symbols of a coordinate metric are built from the partial derivatives
`∂_μ g_{ab}` of its covariant components, so the connection and curvature of a static spherically
symmetric spacetime are read off from how `diag(-f(r), f(r)⁻¹, r², r² sin²θ)` varies along the
chart. This module computes those derivatives for `StaticSphericalMetric`: the components depend on
the chart only through the radial coordinate `r` and the polar angle `θ`, so each partial
derivative is a multiple of the Kronecker deltas `δ_{μr}` and `δ_{μθ}`, and it vanishes on the
off-diagonal components. The tools are the chain rule `deriv_comp_coord` for a function of a single
coordinate, its consequences `deriv_radius_sq` and `deriv_sin_sq` for the two profiles that occur,
the product rule `deriv_mul'`, and linearity `deriv_neg'`.

## ii. Key results

- `StaticSphericalMetric.deriv_comp_coord`, `StaticSphericalMetric.deriv_apply_self` : the chain
  rule `∂_μ (φ ∘ x_ν) = φ' δ_{μν}` for a function of a single coordinate.
- `StaticSphericalMetric.deriv_mul'`, `StaticSphericalMetric.deriv_neg'` : the product rule and
  additivity of `∂_μ` on real-valued functions.
- `StaticSphericalMetric.radius_deriv`, `StaticSphericalMetric.polar_deriv` : derivatives of the
  radial and polar chart coordinates.
- `StaticSphericalMetric.deriv_gComp_tt`, `_rr`, `_thetatheta`, `_phiphi`, `_off` : the complete
  partial-derivative table of the covariant metric components, with
  `StaticSphericalMetric.deriv_gComp_phiphi_radial` and `_polar` the two cases of the `φφ` one.

## iii. Table of contents

- A. The coordinate chain rule, the product rule and linearity
- B. Derivatives of the metric components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=66). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace StaticSpherical

namespace StaticSphericalMetric

/-!

## A. The coordinate chain rule, the product rule and linearity

Every component of a static spherically symmetric metric depends on the chart only through the
coordinates `r` and `θ`, so its spacetime derivative is the ordinary derivative of a profile times
the Kronecker delta of the differentiated slot.

-/

/-- Chain rule for a function of a single coordinate: if `φ` has derivative `φ'` at `x ν`, then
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
  change ContinuousLinearMap.toSpanSingleton ℝ φ' ((Lorentz.Vector.coordCLM ν)
    (Lorentz.Vector.basis μ)) = φ' * (if μ = ν then 1 else 0)
  have hb : (Lorentz.Vector.coordCLM ν) (Lorentz.Vector.basis μ) =
      if μ = ν then (1 : ℝ) else 0 := by
    rw [Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply]
  rw [hb, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact mul_comm _ _

/-- A coordinate function differentiates to the Kronecker delta in its own slot. -/
lemma deriv_apply_self {d : ℕ} (ν μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    ∂_ μ (fun y : SpaceTime d => y ν) x = if μ = ν then 1 else 0 := by
  have h := deriv_comp_coord (fun s : ℝ => s) 1 ν x (hasDerivAt_id (x ν)) μ
  simpa using h

/-- Product rule for spacetime coordinate derivatives of real-valued functions. -/
lemma deriv_mul' {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f g : SpaceTime d → ℝ) (x : SpaceTime d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y * g y) x = ∂_ μ f x * g x + f x * ∂_ μ g x := by
  have hmul : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
    rw [show (fun y => f y * g y) = f * g from rfl]
    simpa using fderiv_mul hf hg
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq, SpaceTime.deriv_eq, hmul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Negation rule for spacetime coordinate derivatives of real-valued functions. -/
lemma deriv_neg' {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → ℝ) (x : SpaceTime d) :
    ∂_ μ (fun y => -f y) x = -∂_ μ f x := by
  rw [SpaceTime.deriv_eq, SpaceTime.deriv_eq]
  have hfun : (fun y : SpaceTime d => -f y) = -f := rfl
  rw [hfun, fderiv_neg]
  simp

/-- The radial coordinate `r` varies only in its own slot. -/
lemma radius_deriv (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y) x = if μ = Sum.inr 0 then 1 else 0 := by
  have h : (fun y : SpaceTime 3 => radius y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact deriv_apply_self (d := 3) (Sum.inr 0) μ x

/-- The polar coordinate `θ` varies only in its own slot. -/
lemma polar_deriv (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => polar y) x = if μ = Sum.inr 1 then 1 else 0 := by
  have h : (fun y : SpaceTime 3 => polar y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  exact deriv_apply_self (d := 3) (Sum.inr 1) μ x

/-- The radius is differentiable everywhere. -/
lemma differentiable_radius (x : SpaceTime 3) : DifferentiableAt ℝ (fun y => radius y) x := by
  have h : (fun y : SpaceTime 3 => radius y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- The polar angle is differentiable everywhere. -/
lemma differentiable_polar (x : SpaceTime 3) : DifferentiableAt ℝ (fun y => polar y) x := by
  have h : (fun y : SpaceTime 3 => polar y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- The squared sine of the polar angle is differentiable everywhere. -/
lemma differentiable_sin_polar_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y => Real.sin (polar y) ^ 2) x :=
  (Real.differentiableAt_sin.comp x (differentiable_polar x)).pow 2

/-- The squared radius `r²` has radial derivative `2r`. -/
lemma deriv_radius_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y ^ 2) x = (2 * radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * radius x) (radius x) := by
    simpa using hasDerivAt_pow 2 (radius x)
  have hfun : (fun y : SpaceTime 3 => radius y ^ 2) = fun y => (fun s : ℝ => s ^ 2) (radius y) :=
    rfl
  rw [hfun]
  exact deriv_comp_coord (fun s : ℝ => s ^ 2) (2 * radius x) (Sum.inr 0) x hd μ

/-- The squared sine of the polar angle has polar derivative `2 sin θ cos θ`. -/
lemma deriv_sin_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => Real.sin (polar y) ^ 2) x =
      (2 * Real.sin (polar x) * Real.cos (polar x)) * (if μ = Sum.inr 1 then 1 else 0) := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * Real.sin (polar x)) (Real.sin (polar x)) := by
    simpa using hasDerivAt_pow 2 (Real.sin (polar x))
  have hd : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (polar x) * Real.cos (polar x)) (polar x) :=
    hsq.comp (polar x) (Real.hasDerivAt_sin (polar x))
  have hfun : (fun y : SpaceTime 3 => Real.sin (polar y) ^ 2) =
      fun y => (fun s : ℝ => Real.sin s ^ 2) (polar y) := rfl
  rw [hfun]
  exact deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2)
    (2 * Real.sin (polar x) * Real.cos (polar x)) (Sum.inr 1) x hd μ

/-!

## B. Derivatives of the metric components

The metric is diagonal, so the off-diagonal components have vanishing derivative, and the four
diagonal components differentiate to the multiples of `δ_{μr}` and `δ_{μθ}` computed here.

-/

/-- Off-diagonal metric components are identically zero, so all their derivatives vanish. -/
lemma deriv_gComp_off (S : StaticSphericalMetric) (x : SpaceTime 3)
    {a b : Fin 1 ⊕ Fin 3} (h : a ≠ b) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.gComp y a b) x = 0 := by
  have hfun : (fun y : SpaceTime 3 => S.gComp y a b) = fun _ => 0 := by
    funext y
    exact gComp_off S y h
  rw [hfun]
  simp

/-- The `tt` component `-f(r)` has radial derivative `-f'(r)`. -/
lemma deriv_gComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radius x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i))
      = fun y => -(S.metricFn (radius y)) := by
    funext y
    exact gComp_tt S y i
  rw [hfun, deriv_neg' μ (fun y => S.metricFn (radius y)) x]
  have hpos : ∂_ μ (fun y : SpaceTime 3 => S.metricFn (radius y)) x =
      deriv S.metricFn (radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
    have h : (fun y : SpaceTime 3 => S.metricFn (radius y))
        = fun y => S.metricFn (y (Sum.inr 0)) := rfl
    rw [h]
    exact deriv_comp_coord S.metricFn (deriv S.metricFn (radius x)) (Sum.inr 0) x
      hf.hasDerivAt μ
  rw [hpos]
  ring

/-- The `rr` component `f(r)⁻¹` has radial derivative `(f⁻¹)'`. -/
lemma deriv_gComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0))
      = fun y => (S.metricFn (radius y))⁻¹ := by
    funext y
    exact gComp_rr S y
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x)) (radius x) :=
    (hf.inv hf0).hasDerivAt
  have h : (fun y : SpaceTime 3 => (S.metricFn (radius y))⁻¹)
      = fun y => (fun s : ℝ => (S.metricFn s)⁻¹) (y (Sum.inr 0)) := rfl
  rw [h]
  exact deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹)
    (deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x)) (Sum.inr 0) x hd μ

/-- The `θθ` component `r²` has radial derivative `2r`. -/
lemma deriv_gComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      (2 * radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1))
      = fun y => radius y ^ 2 := by
    funext y
    exact gComp_thetatheta S y
  rw [hfun]
  exact deriv_radius_sq x μ

/-- The `φφ` component `r² sin²θ` has radial derivative `2r sin²θ` and polar derivative
`2 r² sin θ cos θ`. -/
lemma deriv_gComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      (2 * radius x * Real.sin (polar x) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2))
      = fun y => radius y ^ 2 * Real.sin (polar y) ^ 2 := by
    funext y
    exact gComp_phiphi S y
  rw [hfun]
  rw [deriv_mul' μ (fun y => radius y ^ 2) (fun y => Real.sin (polar y) ^ 2) x
    ((differentiable_radius x).pow 2) (differentiable_sin_polar_sq x)]
  rw [deriv_radius_sq, deriv_sin_sq]
  ring

/-- The radial derivative of `g_{φφ} = r² sin²θ` is `2r sin²θ`. -/
lemma deriv_gComp_phiphi_radial (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      2 * radius x * Real.sin (polar x) ^ 2 := by
  rw [deriv_gComp_phiphi]
  have h1 : (if (Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 0 then (1 : ℝ) else 0) = 1 := by simp
  have h2 : (if (Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1 then (1 : ℝ) else 0) = 0 := by simp
  rw [h1, h2]
  ring

/-- The polar derivative of `g_{φφ} = r² sin²θ` is `2r² sin θ cos θ`. -/
lemma deriv_gComp_phiphi_polar (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x)) := by
  rw [deriv_gComp_phiphi]
  have h1 : (if (Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0 then (1 : ℝ) else 0) = 0 := by simp
  have h2 : (if (Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 1 then (1 : ℝ) else 0) = 1 := by simp
  rw [h1, h2]
  ring

end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity
