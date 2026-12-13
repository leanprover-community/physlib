/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FunProp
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
the product rule `deriv_mul_at`, and linearity `deriv_neg_at`.

## ii. Key results

- `Metrics.Spherical.radius_deriv`, `Metrics.Spherical.polar_deriv` : derivatives of the
  radial and polar chart coordinates.
- `Metrics.Spherical.deriv_radius_sq`, `Metrics.Spherical.deriv_sin_sq` : derivatives of
  the two profiles `r²` and `sin²θ` that the angular metric components contain, and
  `Metrics.Spherical.deriv_radius_sq_sin_sq` for their product.
- `Metrics.Spherical.deriv_comp_radius` : the chain rule `∂_μ (ψ ∘ r) = ψ'(r) δ_{μr}` along a
  profile of the radius.
- `Metrics.Spherical.deriv_neg_metricFn_radius`, `_inv_metricFn_radius` : derivatives of the
  two radial profiles `-f ∘ r` and `f⁻¹ ∘ r` of the `tt` and `rr` components.
- `Metrics.Spherical.deriv_gComp_tt`, `_rr`, `_thetatheta`, `_phiphi`, `_off` : the complete
  partial-derivative table of the covariant metric components, with
  `Metrics.Spherical.deriv_gComp_phiphi_radial` and `_polar` the two cases of the `φφ` one.
- `Metrics.Spherical.contDiffAt_two_gComp` : the covariant components are `C²` at a regular point
  whose radial profile is.

## iii. Table of contents

- A. Derivatives of the radial and angular profiles
- B. Derivatives of the metric components
- C. Smoothness of the metric components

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

namespace Metrics.Spherical

/-!

## A. Derivatives of the radial and angular profiles

Every component of a static spherically symmetric metric depends on the chart only through the
coordinates `r` and `θ`, so its spacetime derivative is the ordinary derivative of a profile times
the Kronecker delta of the differentiated slot. The profile derivatives itself come from the chain
rule `SpaceTime.deriv_comp_coord`.

-/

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

/-- The `φφ` profile `r² sin²θ` has radial derivative `2r sin²θ` and polar derivative
`2 r² sin θ cos θ`. -/
lemma deriv_radius_sq_sin_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y ^ 2 * Real.sin (polar y) ^ 2) x =
      (2 * radius x * Real.sin (polar x) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_mul_at μ (f := fun y => radius y ^ 2)
    (g := fun y => Real.sin (polar y) ^ 2)
    ((differentiable_radius x).pow 2) (differentiable_sin_polar_sq x)]
  rw [deriv_radius_sq, deriv_sin_sq]
  ring

/-- Chain rule for a profile of the radius: `∂_μ (ψ ∘ r) = ψ'(r)` in the radial slot and zero
otherwise. -/
lemma deriv_comp_radius (ψ : ℝ → ℝ) (x : SpaceTime 3)
    (hψ : DifferentiableAt ℝ ψ (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => ψ (radius y)) x = deriv ψ (radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : (fun y : SpaceTime 3 => ψ (radius y)) = fun y => ψ (y (Sum.inr 0)) := rfl
  rw [h]
  exact deriv_comp_coord ψ (deriv ψ (radius x)) (Sum.inr 0) x hψ.hasDerivAt μ

/-- Spacetime derivative of the `g_tt` profile `-f ∘ r`. -/
lemma deriv_neg_metricFn_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => -S.metricFn (radius y)) x =
      -(deriv S.metricFn (radius x) * (if μ = Sum.inr 0 then 1 else 0)) := by
  rw [deriv_neg_at μ (fun y => S.metricFn (radius y)) x]
  congr 1
  have h : (fun y : SpaceTime 3 => S.metricFn (radius y))
      = fun y => S.metricFn (y (Sum.inr 0)) := rfl
  rw [h]
  exact deriv_comp_coord S.metricFn (deriv S.metricFn (radius x)) (Sum.inr 0) x
    hf.hasDerivAt μ

/-- Spacetime derivative of the `g_rr` profile `f⁻¹ ∘ r`. -/
lemma deriv_inv_metricFn_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => (S.metricFn (radius y))⁻¹) x =
      deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x) *
        (if μ = Sum.inr 0 then 1 else 0) :=
  deriv_comp_radius (fun s : ℝ => (S.metricFn s)⁻¹) x (hf.inv hf0) μ

/-!

## B. Derivatives of the metric components

The metric is diagonal, so the off-diagonal components have vanishing derivative, and the four
diagonal components differentiate to the multiples of `δ_{μr}` and `δ_{μθ}` computed here.

-/

/-- Off-diagonal metric components are identically zero, so all their derivatives vanish. -/
lemma deriv_gComp_off (S : StaticSphericalMetric) (x : SpaceTime 3)
    {a b : Fin 1 ⊕ Fin 3} (h : a ≠ b) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y a b) x = 0 := by
  have hfun : (fun y : SpaceTime 3 => gComp S y a b) = fun _ => 0 := by
    funext y
    exact gComp_off S y h
  rw [hfun]
  simp

/-- The `tt` component `-f(r)` has radial derivative `-f'(r)`. -/
lemma deriv_gComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radius x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inl i) (Sum.inl i))
      = fun y => -(S.metricFn (radius y)) := by
    funext y
    exact gComp_tt S y i
  rw [hfun, deriv_neg_metricFn_radius S x hf μ]
  ring

/-- The `rr` component `f(r)⁻¹` has radial derivative `(f⁻¹)'`. -/
lemma deriv_gComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inr 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inr 0) (Sum.inr 0))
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
    ∂_ μ (fun y => gComp S y (Sum.inr 1) (Sum.inr 1)) x =
      (2 * radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inr 1) (Sum.inr 1))
      = fun y => radius y ^ 2 := by
    funext y
    exact gComp_thetatheta S y
  rw [hfun]
  exact deriv_radius_sq x μ

/-- The `φφ` component `r² sin²θ` has radial derivative `2r sin²θ` and polar derivative
`2 r² sin θ cos θ`. -/
lemma deriv_gComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inr 2) (Sum.inr 2)) x =
      (2 * radius x * Real.sin (polar x) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inr 2) (Sum.inr 2))
      = fun y => radius y ^ 2 * Real.sin (polar y) ^ 2 := by
    funext y
    exact gComp_phiphi S y
  rw [hfun, deriv_radius_sq_sin_sq]

/-- The radial derivative of `g_{φφ} = r² sin²θ` is `2r sin²θ`. -/
lemma deriv_gComp_phiphi_radial (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y => gComp S y (Sum.inr 2) (Sum.inr 2)) x =
      2 * radius x * Real.sin (polar x) ^ 2 := by
  rw [deriv_gComp_phiphi]
  have h1 : (if (Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 0 then (1 : ℝ) else 0) = 1 := by simp
  have h2 : (if (Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1 then (1 : ℝ) else 0) = 0 := by simp
  rw [h1, h2]
  ring

/-- The polar derivative of `g_{φφ} = r² sin²θ` is `2r² sin θ cos θ`. -/
lemma deriv_gComp_phiphi_polar (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y => gComp S y (Sum.inr 2) (Sum.inr 2)) x =
      radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x)) := by
  rw [deriv_gComp_phiphi]
  have h1 : (if (Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0 then (1 : ℝ) else 0) = 0 := by simp
  have h2 : (if (Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 1 then (1 : ℝ) else 0) = 1 := by simp
  rw [h1, h2]
  ring

/-!

## C. Smoothness of the metric components

Each covariant component is built from `f ∘ r`, `(f ∘ r)⁻¹`, `r²` and `r² sin²θ`, so it is `C²` at a
regular point whenever the radial profile is. This is what makes the curvature forget the analytic
hypotheses: the algebraic symmetries of the Riemann tensor only need the components to be `C²`.

-/

/-- The radial coordinate is `C²` at every chart point. -/
lemma contDiffAt_two_radius (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => radius y) x := by
  show ContDiffAt ℝ 2 (fun y : SpaceTime 3 => y (Sum.inr 0)) x
  fun_prop

/-- The polar coordinate is `C²` at every chart point. -/
lemma contDiffAt_two_polar (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => polar y) x := by
  show ContDiffAt ℝ 2 (fun y : SpaceTime 3 => y (Sum.inr 1)) x
  fun_prop

/-- A `C²` radial profile read through the radius is `C²`. -/
lemma contDiffAt_two_metricFn_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radius y)) x :=
  hc2.comp x (contDiffAt_two_radius x)

/-- The covariant metric components are `C²` at a regular point whose radial profile is. -/
lemma contDiffAt_two_gComp (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => gComp S y i j) x := by
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radius y)) x :=
    contDiffAt_two_metricFn_radius S x hc2
  have hr : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => radius y) x := contDiffAt_two_radius x
  have hs : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sin (polar y)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_two_polar x)
  have htt : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => -(S.metricFn (radius y))) x := hf.neg
  have hrr : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => (S.metricFn (radius y))⁻¹) x :=
    hf.inv hx.2.1
  have hthth : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => (radius y) ^ 2) x := hr.pow 2
  have hphph : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => (radius y) ^ 2 * Real.sin (polar y) ^ 2) x :=
    (hr.pow 2).mul (hs.pow 2)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gComp, spatialDiag, Sum.elim_inl, Sum.elim_inr, reduceIte, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | exact contDiffAt_const
      | exact htt
      | exact hrr
      | exact hthth
      | exact hphph

end Metrics.Spherical

end GeneralRelativity
