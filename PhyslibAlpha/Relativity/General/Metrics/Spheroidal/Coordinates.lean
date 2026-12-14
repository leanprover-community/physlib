/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The coordinates and the scales of the static spheroidal chart

The derivatives of the prolate spheroidal coordinates `ξ` and `η`, of the profile `f(ξ)` and of the
two scales `A² = a²(sinh²ξ + sin²η)` and `B² = a² sinh²ξ sin²η`.

## i. Overview

Both spheroidal scales are sums and products of `sinh²ξ` and `sin²η`, and the profile enters
only through `f(ξ)` and its reciprocal, so every derivative here is the derivative of a one-
variable factor read along one of the two chart directions. This is the layer below the metric
components: it says nothing about `g`, and it is what `Spheroidal/Derivatives.lean`
differentiates the components of `g` with.

## ii. Key results

- `SpheroidalMetric.deriv_sinh_sq`, `deriv_sin_sq` : the derivatives of the two elementary factors.
- `SpheroidalMetric.differentiableAt_scale`, `differentiableAt_axialScale`,
  `differentiableAt_sinh_cosh`, `differentiableAt_sin_cos` : their differentiability, which is the
  side-goal of every quotient below and of every Christoffel derivative.
- `SpheroidalMetric.deriv_neg_metricFn_radial`, `deriv_inv_metricFn_radial` : the derivatives of
  `-f(ξ)` and of `f(ξ)⁻¹`, and the vanishing of each along the other directions.
- `SpheroidalMetric.deriv_scale_radial`, `deriv_scale_polar`, `deriv_axialScale_radial`,
  `deriv_axialScale_polar` : the derivatives of the two scales.
- `SpheroidalMetric.deriv_scale_any`, `deriv_axialScale_any` : the same in the direction-generic
  form the Christoffel derivatives consume.
- `SpheroidalMetric.contDiffAt_two_scale`, `contDiffAt_two_axialScale` : the two scales are twice
  continuously differentiable.

## iii. Table of contents

- A. The chart coordinates and their differentiability
- B. Derivatives of the profile and of the two scales
- C. The scales in the direction-generic form
- D. Twice continuously differentiable scales

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

variable {x : SpaceTime 3}

/-!

## A. The chart coordinates and their differentiability

The spheroidal coordinates are the chart directions `Sum.inr 0` and `Sum.inr 1`, so their
derivatives are the corresponding Kronecker symbols, and the elementary functions of each one are
differentiable as functions of the point whenever they are differentiable as functions of `ℝ`.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.differentiable_radius`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The derivative of `sinh²ξ` in the direction `μ` is `2 sinh ξ cosh ξ` along `ξ`. -/
lemma deriv_sinh_sq (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x =
      2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) (radialCoord x) := by
    have hd := (Real.hasDerivAt_sinh (radialCoord x)).pow 2
    convert hd using 1
    ring
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2) _ (Sum.inr 0) x h μ

-- TODO(dedup): duplicate of `StaticSphericalMetric.deriv_sin_sq`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The derivative of `sin²η` in the direction `μ` is `2 sin η cos η` along `η`. -/
lemma deriv_sin_sq (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x =
      2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
        (if μ = Sum.inr 1 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) (polarAngle x) := by
    have hd := (Real.hasDerivAt_sin (polarAngle x)).pow 2
    convert hd using 1
    ring
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2) _ (Sum.inr 1) x h μ

/-- The angular scale `a²(sinh²ξ + sin²η)` is differentiable as a function of the point. -/
lemma differentiableAt_scale (S : SpheroidalMetric) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.scale y) x := by
  simp only [scale]
  exact (differentiableAt_const _).mul
    (((Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).add
      ((Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2))

/-- The axial scale `a² sinh²ξ sin²η` is differentiable as a function of the point. -/
lemma differentiableAt_axialScale (S : SpheroidalMetric) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.axialScale y) x := by
  simp only [axialScale]
  exact (differentiableAt_const _).mul
    (((Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).mul
      ((Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2))

/-- `sinh ξ cosh ξ` is differentiable as a function of the point. -/
lemma differentiableAt_sinh_cosh (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y)) x :=
  (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).mul
    (Real.differentiableAt_cosh.comp x (differentiableAt_coord (Sum.inr 0) x))

/-- `sin η cos η` is differentiable as a function of the point. -/
lemma differentiableAt_sin_cos (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y)) x :=
  (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).mul
    (Real.differentiableAt_cos.comp x (differentiableAt_coord (Sum.inr 1) x))

/-!

## B. Derivatives of the profile and of the two scales

The profile enters the metric only through `-f(ξ)` and `f(ξ)⁻¹`, and the two scales are
`a²(sinh²ξ + sin²η)` and `a² sinh²ξ sin²η`. Each derivative below is the derivative of one of those
one-variable factors read along `ξ` or `η`, so each vanishes in the direction the factor does not
depend on.

-/

/-- `∂_ξ (-f(ξ)) = -f'`. -/
lemma deriv_neg_metricFn_radial (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x =
      -(deriv S.metricFn (radialCoord x)) := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_η (-f(ξ)) = 0`. -/
lemma deriv_neg_metricFn_polar (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h
    (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_t` of a function of `ξ` alone vanishes. -/
lemma deriv_neg_metricFn_time (S : SpheroidalMetric) (x : SpaceTime 3) (j : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inl j) (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h
    (Sum.inl j)
  have hne : ((Sum.inl j : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_ξ f(ξ)⁻¹ = -f'/f²`. -/
lemma deriv_inv_metricFn_radial (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_η f(ξ)⁻¹ = 0`. -/
lemma deriv_inv_metricFn_polar (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h
    (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_t` of a function of `ξ` alone vanishes, in the inverse form. -/
lemma deriv_inv_metricFn_time (S : SpheroidalMetric) (x : SpaceTime 3) (j : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inl j) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h
    (Sum.inl j)
  have hne : ((Sum.inl j : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_ξ a²(sinh²ξ + sin²η) = a²·2 sinh ξ cosh ξ`. -/
lemma deriv_scale_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2
  rw [SpaceTime.deriv_const_mul_at (f := fun y : SpaceTime 3 =>
    Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2) (Sum.inr 0) (S.a ^ 2)
    (hsinh.add hsin)]
  congr 1
  rw [SpaceTime.deriv_add_at (Sum.inr 0) hsinh hsin, deriv_sinh_sq, deriv_sin_sq]
  simp

/-- `∂_η a²(sinh²ξ + sin²η) = a²·2 sin η cos η`. -/
lemma deriv_scale_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2
  rw [SpaceTime.deriv_const_mul_at (f := fun y : SpaceTime 3 =>
    Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2) (Sum.inr 1) (S.a ^ 2)
    (hsinh.add hsin)]
  congr 1
  rw [SpaceTime.deriv_add_at (Sum.inr 1) hsinh hsin, deriv_sinh_sq, deriv_sin_sq]
  simp

/-- `∂_ξ a² sinh²ξ sin²η = a²·2 sinh ξ cosh ξ sin²η`. -/
lemma deriv_axialScale_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2
  rw [SpaceTime.deriv_const_mul_at (f := fun y : SpaceTime 3 =>
    Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) (Sum.inr 0) (S.a ^ 2)
    (hsinh.mul hsin)]
  congr 1
  rw [SpaceTime.deriv_mul_at (Sum.inr 0) hsinh hsin, deriv_sinh_sq, deriv_sin_sq]
  simp

/-- `∂_η a² sinh²ξ sin²η = a² sinh²ξ·2 sin η cos η`. -/
lemma deriv_axialScale_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x =
      S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
        (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2
  rw [SpaceTime.deriv_const_mul_at (f := fun y : SpaceTime 3 =>
    Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) (Sum.inr 1) (S.a ^ 2)
    (hsinh.mul hsin)]
  congr 1
  rw [SpaceTime.deriv_mul_at (Sum.inr 1) hsinh hsin, deriv_sinh_sq, deriv_sin_sq]
  simp

/-!

## C. The scales in the direction-generic form

The Christoffel derivatives consume the scales in a single statement covering all directions, with
the Kronecker symbol left in place rather than a case split on `ξ` and `η`.

-/

/-- `∂_μ (-f(ξ))` vanishes away from the radial direction. -/
lemma deriv_neg_metricFn_ne (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h μ
  have hne : ((μ : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp [hμ]
  simpa [radialCoord, hne] using key

/-- `∂_μ (-f(ξ))` is `-f'` radially and vanishes otherwise. -/
lemma deriv_neg_metricFn_any (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_neg_metricFn_radial S x hf
  · rw [deriv_neg_metricFn_ne S x hf μ hξ]
    simp [hξ]

/-- `∂_μ (f(ξ)⁻¹)` vanishes away from the radial direction. -/
lemma deriv_inv_metricFn_ne (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2)
      (radialCoord x) := hf.hasDerivAt.inv hf0
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h μ
  have hne : ((μ : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp [hμ]
  simpa [radialCoord, hne] using key

/-- `∂_μ (f(ξ)⁻¹)` is `-f'/f²` radially and vanishes otherwise. -/
lemma deriv_inv_metricFn_any (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_inv_metricFn_radial S x hf hf0
  · rw [deriv_inv_metricFn_ne S x hf hf0 μ hξ]
    simp [hξ]

/-- `∂_μ f'(ξ)` vanishes away from the radial direction. -/
lemma deriv_deriv_metricFn_ne (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => deriv S.metricFn (radialCoord y)) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => deriv S.metricFn s)
      (deriv (deriv S.metricFn) (radialCoord x)) (radialCoord x) := hf'.hasDerivAt
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s) _
    (Sum.inr 0) x h μ
  have hne : ((μ : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp [hμ]
  simpa [radialCoord, hne] using key

/-- `∂_μ f'(ξ)` is `f''` radially and vanishes in the other directions. -/
lemma deriv_deriv_metricFn_any (S : SpheroidalMetric) (x : SpaceTime 3)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => deriv S.metricFn (radialCoord y)) x =
      deriv (deriv S.metricFn) (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    have h : HasDerivAt (fun s : ℝ => deriv S.metricFn s)
        (deriv (deriv S.metricFn) (radialCoord x)) (radialCoord x) := hf'.hasDerivAt
    have key := SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s) _
      (Sum.inr 0) x h (Sum.inr 0)
    simpa [radialCoord] using key
  · rw [deriv_deriv_metricFn_ne S x hf' μ hξ]
    simp [hξ]

/-- `∂_μ a²(sinh²ξ + sin²η)` vanishes away from the two chart directions. -/
lemma deriv_scale_ne (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x = 0 := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2
  have h1 : ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x = 0 := by
    simpa [hξ] using deriv_sinh_sq (x := x) μ
  have h2 : ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x = 0 := by
    simpa [hη] using deriv_sin_sq (x := x) μ
  have hA : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) hsinh, h1, mul_zero]
  have hB : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sin (polarAngle y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) hsin, h2, mul_zero]
  have hAB : ∂_ μ (fun y : SpaceTime 3 =>
      S.a ^ 2 * Real.sinh (radialCoord y) ^ 2 + S.a ^ 2 * Real.sin (polarAngle y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_add_at μ (hsinh.const_mul _) (hsin.const_mul _), hA, hB]
    ring
  simpa only [mul_add] using hAB

/-- `∂_μ a² sinh²ξ sin²η` vanishes away from the two chart directions. -/
lemma deriv_axialScale_ne (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x = 0 := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2
  have h1 : ∂_ μ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x = 0 := by
    simpa [hξ] using deriv_sinh_sq (x := x) μ
  have h2 : ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x = 0 := by
    simpa [hη] using deriv_sin_sq (x := x) μ
  have hA : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) hsinh, h1, mul_zero]
  have hAB : ∂_ μ (fun y : SpaceTime 3 => (S.a ^ 2 * Real.sinh (radialCoord y) ^ 2) *
      Real.sin (polarAngle y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_mul_at μ (hsinh.const_mul _) hsin, hA, h2]
    ring
  simpa only [mul_assoc] using hAB

/-- `∂_μ a²(sinh²ξ + sin²η)` along the two chart directions and zero otherwise. -/
lemma deriv_scale_any (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x))
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))
       else 0) := by
  change ∂_ μ (fun y : SpaceTime 3 =>
    S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2)) x = _
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_scale_radial S x
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_scale_polar S x
    · rw [deriv_scale_ne S x μ hξ hη]
      simp [hξ, hη]

/-- `∂_μ a² sinh²ξ sin²η` along the two chart directions and zero otherwise. -/
lemma deriv_axialScale_any (S : SpheroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2)
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
          (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))
       else 0) := by
  change ∂_ μ (fun y : SpaceTime 3 =>
    S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x = _
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_axialScale_radial S x
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_axialScale_polar S x
    · rw [deriv_axialScale_ne S x μ hξ hη]
      simp [hξ, hη]

/-!

## D. Twice continuously differentiable scales

A scale differentiated twice needs the differentiability below: the first derivative is a product of
the profile with `sinh ξ cosh ξ` or `sin η cos η`, and the second one differentiates that product
again.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.differentiable_radius`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- A `C²` profile read through the radial coordinate is `C²`. -/
lemma contDiffAt_two_metricFn_radial (S : SpheroidalMetric) (x : SpaceTime 3)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
  hc2.comp x (contDiffAt_coord (Sum.inr 0) 2 x)

/-- The common scale `a²(sinh²ξ + sin²η)` is `C²`. -/
lemma contDiffAt_two_scale (S : SpheroidalMetric) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x := by
  have hsinh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x :=
    Real.contDiff_sinh.contDiffAt.comp x (contDiffAt_coord (Sum.inr 0) 2 x)
  have hsin : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sin (polarAngle y)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_coord (Sum.inr 1) 2 x)
  have h : (fun y : SpaceTime 3 => S.scale y) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2) := rfl
  rw [h]
  exact ContDiffAt.mul contDiffAt_const ((hsinh.pow 2).add (hsin.pow 2))

/-- The axial scale `a² sinh²ξ sin²η` is `C²`. -/
lemma contDiffAt_two_axialScale (S : SpheroidalMetric) (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x := by
  have hsinh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sinh (radialCoord y)) x :=
    Real.contDiff_sinh.contDiffAt.comp x (contDiffAt_coord (Sum.inr 0) 2 x)
  have hsin : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sin (polarAngle y)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_coord (Sum.inr 1) 2 x)
  have h : (fun y : SpaceTime 3 => S.axialScale y) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) := rfl
  rw [h]
  exact ContDiffAt.mul contDiffAt_const ((hsinh.pow 2).mul (hsin.pow 2))

end SpheroidalMetric

end Spheroidal

end Metrics

end GeneralRelativity
