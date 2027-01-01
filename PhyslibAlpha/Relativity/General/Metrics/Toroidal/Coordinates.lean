/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Basic
public import Physlib.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Coordinate derivatives of the scales of the static toroidal chart

The derivatives of the chart's coordinates, of the conformal factor `D = cosh ξ - cos η` and of the
two scales `A² = a²/D²` and `B² = a² sinh²ξ/D²`.

## i. Overview

Unlike the spheroidal, parabolic and hyperboloidal charts, the toroidal scales are not products of
one-variable factors. Both are built from the conformal factor `D = cosh ξ - cos η`, which depends
on the two chart coordinates at once:

`A² = a²/D²`, `B² = a² sinh²ξ/D²`.

So a partial derivative of a scale vanishes in neither spatial direction, and no derivative can be
read off from `SpaceTime.deriv_comp_coord` alone, which only reaches a one-variable function of a
single coordinate. The work is therefore staged: the derivative of `D` in each direction, then of
`D²`, then — through the inverse rule `SpaceTime.deriv_inv` — of the scale itself.

This is the layer below the metric components: it says nothing about `g`, and it is what
`Toroidal/Derivatives.lean` differentiates the components of `g` with.

## ii. Key results

- `ToroidalMetric.differentiableAt_conformal`, `deriv_conformal_xi`, `deriv_conformal_eta` : the
  conformal factor `cosh ξ - cos η` and its two derivatives.
- `ToroidalMetric.differentiableAt_sinh_xi`, `differentiableAt_cosh_xi`, `differentiableAt_sin_eta`,
  `differentiableAt_cos_eta`, `differentiableAt_cosh_mul_cos`, `differentiableAt_sinh_sq_xi` : the
  elementary functions of the two coordinates are differentiable as functions of the point, which is
  the side-goal every derivative below shares.
- `ToroidalMetric.deriv_sinh_sq_xi`, `deriv_sinh_sq_eta` : the derivatives of `sinh²ξ`.
- `ToroidalMetric.deriv_scale_xi`, `deriv_scale_eta` : `∂_ξ A² = -2a² sinh ξ/D³` and
  `∂_η A² = -2a² sin η/D³`.
- `ToroidalMetric.deriv_axialScale_xi`, `deriv_axialScale_eta` : `∂_ξ B² =
  2a² sinh ξ(1 - cosh ξ cos η)/D³` and `∂_η B² = -2a² sinh²ξ sin η/D³`.
- `ToroidalMetric.deriv_cosh_ne`, `deriv_cos_ne`, `deriv_sinh_sq_ne` : the chart functions have
  vanishing derivative in the directions they do not depend on, and `deriv_scale_ne`,
  `deriv_axialScale_ne` say the same for the two scales.
- `ToroidalMetric.deriv_conformal_any` : the conformal factor in the single direction-generic form.

## iii. Table of contents

- A. The chart coordinates and the conformal factor
- B. Derivatives of the scales

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The chart coordinates and the conformal factor

The conformal factor `D = cosh ξ - cos η` is what makes this chart different: it is the one
quantity in the family that mixes the two coordinates additively.

-/

/-- The conformal factor `D = cosh ξ - cos η` is differentiable. -/
lemma differentiableAt_conformal (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x :=
  (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).sub
    (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x))

/-- `sinh ξ` is differentiable as a function of the point. -/
lemma differentiableAt_sinh_xi (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (xiCoord y)) x :=
  Real.differentiableAt_sinh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)

/-- `cosh ξ` is differentiable as a function of the point. -/
lemma differentiableAt_cosh_xi (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.cosh (xiCoord y)) x :=
  Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)

/-- `sin η` is differentiable as a function of the point. -/
lemma differentiableAt_sin_eta (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (etaCoord y)) x :=
  Real.differentiableAt_sin.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)

/-- `cos η` is differentiable as a function of the point. -/
lemma differentiableAt_cos_eta (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.cos (etaCoord y)) x :=
  Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)

/-- `sinh²ξ` is differentiable as a function of the point. -/
lemma differentiableAt_sinh_sq_xi (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) x :=
  (differentiableAt_sinh_xi x).pow 2

/-- `cosh ξ cos η` is differentiable as a function of the point. -/
lemma differentiableAt_cosh_mul_cos (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (xiCoord y) * Real.cos (etaCoord y)) x :=
  (differentiableAt_cosh_xi x).mul (differentiableAt_cos_eta x)

/-- The axial factor `1 - cosh ξ cos η` is differentiable as a function of the point. -/
lemma differentiableAt_one_sub_cosh_mul_cos (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => 1 - Real.cosh (xiCoord y) * Real.cos (etaCoord y)) x :=
  (differentiableAt_const 1).sub (differentiableAt_cosh_mul_cos x)

/-- The profile read through the radial coordinate is differentiable as a function of the point. -/
lemma differentiableAt_metricFn_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.metricFn (xiCoord y)) x :=
  hf.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)

/-- `∂_ξ cosh ξ = sinh ξ`. -/
lemma deriv_cosh_xi (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.cosh (xiCoord y)) x =
      Real.sinh (xiCoord x) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (xiCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (xiCoord x)) (Sum.inr 0)
  simpa [xiCoord] using h

/-- `∂_η cosh ξ = 0`. -/
lemma deriv_cosh_eta (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.cosh (xiCoord y)) x = 0 := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (xiCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (xiCoord x)) (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [xiCoord, hne] using h

/-- `∂_η cos η = -sin η`. -/
lemma deriv_cos_eta (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.cos (etaCoord y)) x =
      -Real.sin (etaCoord x) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (etaCoord x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (etaCoord x)) (Sum.inr 1)
  simpa [etaCoord] using h

/-- `∂_ξ cos η = 0`. -/
lemma deriv_cos_xi (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.cos (etaCoord y)) x = 0 := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (etaCoord x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (etaCoord x)) (Sum.inr 0)
  have hne : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simpa [etaCoord, hne] using h

/-- `∂_μ cosh ξ = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_cosh_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cosh (xiCoord y)) x = 0 := by
  have hd := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (xiCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (xiCoord x)) μ
  simp only [h] at hd
  simpa [xiCoord] using hd

/-- `∂_μ cos η = 0` for any direction `μ` other than `η`. -/
lemma deriv_cos_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (h : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cos (etaCoord y)) x = 0 := by
  have hd := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (etaCoord x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (etaCoord x)) μ
  simp only [h] at hd
  simpa [etaCoord] using hd

/-- `∂_μ sinh²ξ = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_sinh_sq_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) x = 0 := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (xiCoord x) :=
    ((Real.hasDerivAt_sinh (xiCoord x)).pow 2).congr_deriv (by norm_num)
  have hcomp := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (Sum.inr 0) x hd μ
  simp only [h] at hcomp
  simpa [xiCoord] using hcomp

/-- `∂_ξ (cosh ξ - cos η) = sinh ξ`. -/
lemma deriv_conformal_xi (x : SpaceTime 3) :
    ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x =
      Real.sinh (xiCoord x) := by
  rw [SpaceTime.deriv_sub (Sum.inr 0)
    (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (etaCoord y))
    (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))
    (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)),
    deriv_cosh_xi, deriv_cos_xi, sub_zero]

/-- `∂_η (cosh ξ - cos η) = sin η`. -/
lemma deriv_conformal_eta (x : SpaceTime 3) :
    ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x =
      Real.sin (etaCoord x) := by
  rw [SpaceTime.deriv_sub (Sum.inr 1)
    (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (etaCoord y))
    (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))
    (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)),
    deriv_cosh_eta, deriv_cos_eta, zero_sub, neg_neg]

/-- `∂_μ cosh ξ = sinh ξ` in the radial direction and zero in the other three. -/
lemma deriv_cosh_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cosh (xiCoord y)) x =
      Real.sinh (xiCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s) (Real.sinh (xiCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_cosh (xiCoord x)) μ
  simpa only [xiCoord] using h

/-- `∂_μ sinh ξ = cosh ξ` in the radial direction and zero in the other three. -/
lemma deriv_sinh_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (xiCoord y)) x =
      Real.cosh (xiCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s) (Real.cosh (xiCoord x))
    (Sum.inr 0) x (Real.hasDerivAt_sinh (xiCoord x)) μ
  simpa only [xiCoord] using h

/-- `∂_μ cos η = -sin η` in the angular direction and zero in the other three. -/
lemma deriv_cos_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cos (etaCoord y)) x =
      -Real.sin (etaCoord x) * (if μ = Sum.inr 1 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cos s) (-Real.sin (etaCoord x))
    (Sum.inr 1) x (Real.hasDerivAt_cos (etaCoord x)) μ
  simpa only [etaCoord] using h

/-- `∂_μ sin η = cos η` in the angular direction and zero in the other three. -/
lemma deriv_sin_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (etaCoord y)) x =
      Real.cos (etaCoord x) * (if μ = Sum.inr 1 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s) (Real.cos (etaCoord x))
    (Sum.inr 1) x (Real.hasDerivAt_sin (etaCoord x)) μ
  simpa only [etaCoord] using h

/-- `∂_μ sinh²ξ = 2 sinh ξ cosh ξ` in the radial direction and zero in the other three. -/
lemma deriv_sinh_sq_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) x =
      2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (xiCoord x) :=
    ((Real.hasDerivAt_sinh (xiCoord x)).pow 2).congr_deriv (by norm_num)
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (Sum.inr 0) x hd μ
  simpa only [xiCoord] using h

/-- The conformal factor is constant in the time and azimuthal directions. -/
lemma deriv_conformal_ne (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 =>
      Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x = 0 := by
  rw [SpaceTime.deriv_sub μ
    (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (etaCoord y))
    (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))
    (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)),
    deriv_cosh_ne x μ hξ, deriv_cos_ne x μ hη, sub_zero]

/-- `∂_μ (cosh ξ - cos η)` in every direction: `sinh ξ` along `ξ` and `sin η` along `η`. -/
lemma deriv_conformal_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 =>
      Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x =
      Real.sinh (xiCoord x) * (if μ = Sum.inr 0 then 1 else 0) +
        Real.sin (etaCoord x) * (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_sub μ
    (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y))
    (g := fun y : SpaceTime 3 => Real.cos (etaCoord y))
    (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))
    (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)),
    deriv_cosh_any, deriv_cos_any]
  simp only [neg_mul, sub_neg_eq_add]

/-!

## B. Derivatives of the scales

-/

/-- `∂_ξ A² = -2a² sinh ξ/D³`, for `D = cosh ξ - cos η`. -/
lemma deriv_scale_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.scale y) x =
      -(2 * S.a ^ 2 * Real.sinh (xiCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdf : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x =
      2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) *
        Real.sinh (xiCoord x) := by
    have hmul := SpaceTime.deriv_mul_apply (Sum.inr 0)
      (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y))
      (g := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) hDd hDd
    simp only [pow_two]
    rw [hmul, deriv_conformal_xi]
    ring
  simp only [scale_eq, conformal, div_eq_mul_inv]
  rw [SpaceTime.deriv_const_mul
      (f := fun y : SpaceTime 3 =>
        ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹)
      (Sum.inr 0) (S.a ^ 2) (hf.inv hf0),
    SpaceTime.deriv_inv (Sum.inr 0) hf hf0, hdf]
  field_simp

/-- `∂_η sinh²ξ = 0`. -/
lemma deriv_sinh_sq_eta (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) x = 0 := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (xiCoord x) :=
    ((Real.hasDerivAt_sinh (xiCoord x)).pow 2).congr_deriv (by norm_num)
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (Sum.inr 0) x hd (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [xiCoord, hne] using h

/-- `∂_η A² = -2a² sin η/D³`, for `D = cosh ξ - cos η`. -/
lemma deriv_scale_eta (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.scale y) x =
      -(2 * S.a ^ 2 * Real.sin (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdf : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x =
      2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) *
        Real.sin (etaCoord x) := by
    have hmul := SpaceTime.deriv_mul_apply (Sum.inr 1)
      (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y))
      (g := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) hDd hDd
    simp only [pow_two]
    rw [hmul, deriv_conformal_eta]
    ring
  simp only [scale_eq, conformal, div_eq_mul_inv]
  rw [SpaceTime.deriv_const_mul
      (f := fun y : SpaceTime 3 =>
        ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹)
      (Sum.inr 1) (S.a ^ 2) (hf.inv hf0),
    SpaceTime.deriv_inv (Sum.inr 1) hf hf0, hdf]
  field_simp

/-- `∂_η B² = -2a² sinh²ξ sin η/D³`, for `D = cosh ξ - cos η`. -/
lemma deriv_axialScale_eta (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.axialScale y) x =
      -(2 * S.a ^ 2 * Real.sinh (xiCoord x) ^ 2 * Real.sin (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hg : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2) x :=
    (((Real.differentiableAt_sinh.comp x
      (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).pow 2)).const_mul
      (S.a ^ 2)
  have hdf : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul
      (f := fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) (Sum.inr 1) (S.a ^ 2)
      ((Real.differentiableAt_sinh.comp x
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).pow 2),
      deriv_sinh_sq_eta, mul_zero]
  have hdg : ∂_ (Sum.inr 1)
      (fun y : SpaceTime 3 => ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹) x =
      -(2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) *
        Real.sin (etaCoord x)) /
        ((Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2) ^ 2 := by
    have hsq : ∂_ (Sum.inr 1)
        (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x =
        2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) *
          Real.sin (etaCoord x) := by
      have hmul := SpaceTime.deriv_mul_apply (Sum.inr 1)
        (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y))
        (g := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) hDd hDd
      simp only [pow_two]
      rw [hmul, deriv_conformal_eta]
      ring
    rw [SpaceTime.deriv_inv (Sum.inr 1) hf hf0, hsq]
    field_simp
  simp only [axialScale_eq, conformal, div_eq_mul_inv]
  rw [SpaceTime.deriv_mul_apply (Sum.inr 1)
    (f := fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2)
    (g := fun y : SpaceTime 3 =>
      ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹) hg (hf.inv hf0),
    hdf, hdg]
  field_simp
  ring

/-- `∂_ξ sinh²ξ = 2 sinh ξ cosh ξ`. -/
lemma deriv_sinh_sq_xi (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) x =
      2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x) := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh s ^ 2)
      (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (xiCoord x) :=
    ((Real.hasDerivAt_sinh (xiCoord x)).pow 2).congr_deriv (by norm_num)
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s ^ 2)
    (2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x)) (Sum.inr 0) x hd (Sum.inr 0)
  simpa [xiCoord] using h

/-- `∂_ξ B² = 2a² sinh ξ(1 - cosh ξ cos η)/D³`, for `D = cosh ξ - cos η`.

The factor `1 - cosh ξ cos η` is the `cosh²ξ - sinh²ξ = 1` identity written into the chart
variables: it is what distinguishes this scale from the axial scales of the other charts, whose
radial derivative is a plain product. -/
lemma deriv_axialScale_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.axialScale y) x =
      2 * S.a ^ 2 * Real.sinh (xiCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hg : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2) x :=
    (((Real.differentiableAt_sinh.comp x
      (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).pow 2)).const_mul
      (S.a ^ 2)
  have hdf : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2) x =
      2 * S.a ^ 2 * Real.sinh (xiCoord x) * Real.cosh (xiCoord x) := by
    rw [SpaceTime.deriv_const_mul
      (f := fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) (Sum.inr 0) (S.a ^ 2)
      ((Real.differentiableAt_sinh.comp x
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).pow 2),
      deriv_sinh_sq_xi]
    ring
  have hdg : ∂_ (Sum.inr 0)
      (fun y : SpaceTime 3 => ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹) x =
      -(2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) *
        Real.sinh (xiCoord x)) /
        ((Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2) ^ 2 := by
    have hsq : ∂_ (Sum.inr 0)
        (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x =
        2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) *
          Real.sinh (xiCoord x) := by
      have hmul := SpaceTime.deriv_mul_apply (Sum.inr 0)
        (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y))
        (g := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) hDd hDd
      simp only [pow_two]
      rw [hmul, deriv_conformal_xi]
      ring
    rw [SpaceTime.deriv_inv (Sum.inr 0) hf hf0, hsq]
    field_simp
  simp only [axialScale_eq, conformal, div_eq_mul_inv]
  rw [SpaceTime.deriv_mul_apply (Sum.inr 0)
    (f := fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2)
    (g := fun y : SpaceTime 3 =>
      ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹) hg (hf.inv hf0),
    hdf, hdg]
  have hkey : Real.cosh (xiCoord x) *
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) - Real.sinh (xiCoord x) ^ 2 =
      1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x) := by
    linear_combination Real.cosh_sq_sub_sinh_sq (xiCoord x)
  field_simp
  linear_combination (S.a ^ 2 * Real.sinh (xiCoord x)) * hkey

/-- The angular scale does not depend on a direction `μ` other than `ξ` and `η`, so its derivative
there vanishes. -/
lemma deriv_scale_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x = 0 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hdf : ∂_ μ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x = 0 := by
    have hmul := SpaceTime.deriv_mul_apply μ
      (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y))
      (g := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) hDd hDd
    have hsub : ∂_ μ
        (fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x = 0 := by
      rw [SpaceTime.deriv_sub μ
        (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y))
        (g := fun y : SpaceTime 3 => Real.cos (etaCoord y))
        (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))
        (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)),
        deriv_cosh_ne x μ hξ, deriv_cos_ne x μ hη, sub_zero]
    simp only [pow_two]
    rw [hmul, hsub]
    ring
  simp only [scale_eq, conformal, div_eq_mul_inv]
  rw [SpaceTime.deriv_const_mul
      (f := fun y : SpaceTime 3 =>
        ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹)
      μ (S.a ^ 2) (hf.inv hf0),
    SpaceTime.deriv_inv μ hf hf0, hdf]
  ring

/-- The axial scale does not depend on a direction `μ` other than `ξ` and `η`. -/
lemma deriv_axialScale_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x = 0 := by
  have hDd := differentiableAt_conformal (x := x)
  have hf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x :=
    hDd.pow 2
  have hf0 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hg : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2) x :=
    (((Real.differentiableAt_sinh.comp x
      (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).pow 2)).const_mul
      (S.a ^ 2)
  have hdf : ∂_ μ (fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2) x = 0 := by
    rw [SpaceTime.deriv_const_mul
      (f := fun y : SpaceTime 3 => Real.sinh (xiCoord y) ^ 2) μ (S.a ^ 2)
      ((Real.differentiableAt_sinh.comp x
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).pow 2),
      deriv_sinh_sq_ne x μ hξ, mul_zero]
  have hdg : ∂_ μ
      (fun y : SpaceTime 3 =>
        ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹) x = 0 := by
    have hsq : ∂_ μ
        (fun y : SpaceTime 3 =>
          (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2) x = 0 := by
      have hmul := SpaceTime.deriv_mul_apply μ
        (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y))
        (g := fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) hDd hDd
      have hsub : ∂_ μ
          (fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x = 0 := by
        rw [SpaceTime.deriv_sub μ
          (f := fun y : SpaceTime 3 => Real.cosh (xiCoord y))
          (g := fun y : SpaceTime 3 => Real.cos (etaCoord y))
          (Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))
          (Real.differentiableAt_cos.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)),
          deriv_cosh_ne x μ hξ, deriv_cos_ne x μ hη, sub_zero]
      simp only [pow_two]
      rw [hmul, hsub]
      ring
    rw [SpaceTime.deriv_inv μ hf hf0, hsq]
    ring
  simp only [axialScale_eq, conformal, div_eq_mul_inv]
  rw [SpaceTime.deriv_mul_apply μ
    (f := fun y : SpaceTime 3 => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2)
    (g := fun y : SpaceTime 3 =>
      ((Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 2)⁻¹) hg (hf.inv hf0),
    hdf, hdg]
  ring

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
