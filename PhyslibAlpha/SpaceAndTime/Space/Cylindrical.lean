/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-!

# Cylindrical coordinates

The coordinates and the unit vectors of a cylindrical system.

## i. Overview

The point with cylindrical coordinates `R`, `φ`, `Z` has the Cartesian coordinates `R cos φ`,
`R sin φ` and `Z`. The unit vectors in the directions of increasing `R`, `φ` and `Z` form an
orthonormal frame with `e_R ⨯ e_φ = e_Z`.

The gradient, divergence and curl are given for `R ≠ 0` in terms of the derivatives with respect to
the coordinates and of the components in this frame. The formulas contain `1 / R`. On the axis the
frame is not defined by the position, and fields are regular there only under conditions on the
components. A continuous vector field with components that do not depend on `φ` has no radial and
azimuthal components on the axis.

## ii. Key results

- `Space.cylindricalPoint` : The point with given cylindrical coordinates.
- `Space.radialUnit`, `Space.azimuthalUnit`, `Space.axialUnit` : The frame.
- `Space.grad_cylindrical` : The gradient.
- `Space.div_cylindrical` : The divergence.
- `Space.curl_cylindrical` : The curl.
- `Space.inner_axis_eq_zero_of_axisymmetric` : Regularity on the axis.

## iii. Table of contents

- A. Points and frame
- B. Derivatives with respect to the coordinates
- C. The gradient
- D. The divergence and the curl
- E. Regularity on the axis

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 6 and 7, for the
  gradient, the divergence and the curl in cylindrical coordinates. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Space

open Space InnerProductSpace Matrix Real

/-!

## A. Points and frame

-/

/-- The point with the cylindrical coordinates `R`, `φ` and `Z`. -/
noncomputable def cylindricalPoint (R φ Z : ℝ) : Space :=
  (R * cos φ) • basis 0 + (R * sin φ) • basis 1 + Z • basis 2

/-- The unit vector `e_R = (cos φ, sin φ, 0)` in the radial direction. -/
noncomputable def radialUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[cos φ, sin φ, 0]

/-- The unit vector `e_φ = (-sin φ, cos φ, 0)` in the azimuthal direction. -/
noncomputable def azimuthalUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-sin φ, cos φ, 0]

/-- The unit vector `e_Z = (0, 0, 1)` in the direction of the axis. -/
noncomputable def axialUnit : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- Every point of space has cylindrical coordinates with `0 ≤ R`. -/
lemma exists_cylindricalPoint (x : Space) : ∃ R φ Z, 0 ≤ R ∧ x = cylindricalPoint R φ Z := by
  refine ⟨‖(⟨x 0, x 1⟩ : ℂ)‖, Complex.arg ⟨x 0, x 1⟩, x 2, norm_nonneg _, ?_⟩
  ext i
  fin_cases i <;>
  simp [cylindricalPoint, basis_apply, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- The frame is orthonormal. -/
lemma orthonormal_cylindrical (φ : ℝ) :
    Orthonormal ℝ ![radialUnit φ, azimuthalUnit φ, axialUnit] := by
  have h := sin_sq_add_cos_sq φ
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_eq_three]
  fin_cases i <;> fin_cases j <;>
  simp [radialUnit, azimuthalUnit, axialUnit] <;> linarith

/-- The frame is right handed, `e_R ⨯ e_φ = e_Z`. -/
lemma radialUnit_cross_azimuthalUnit (φ : ℝ) : radialUnit φ ⨯ₑ₃ azimuthalUnit φ = axialUnit := by
  have h := sin_sq_add_cos_sq φ
  ext i
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two] <;>
  simp [radialUnit, azimuthalUnit, axialUnit]
  linarith

/-!

## B. Derivatives with respect to the coordinates

-/

variable {R φ Z : ℝ}

/-- The chain rule for a function on space along a curve, in terms of partial derivatives. -/
private lemma hasDerivAt_comp_curve {f : Space → ℝ} {γ : ℝ → Space} {t : ℝ} {a : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ (∑ i, a i • (basis i : Space)) t) :
    HasDerivAt (fun t => f (γ t)) (∑ i, a i * ∂[i] f (γ t)) t := by
  refine (hf.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  simp only [map_sum, map_smul, smul_eq_mul, ← Space.deriv_eq]

/-- The derivative of a function with respect to the radius. -/
lemma hasDerivAt_cylindricalPoint_radius {f : Space → ℝ}
    (hf : DifferentiableAt ℝ f (cylindricalPoint R φ Z)) :
    HasDerivAt (fun R => f (cylindricalPoint R φ Z))
      (cos φ * ∂[0] f (cylindricalPoint R φ Z) + sin φ * ∂[1] f (cylindricalPoint R φ Z)) R := by
  have h := hasDerivAt_comp_curve (γ := fun R => cylindricalPoint R φ Z) (a := ![cos φ, sin φ, 0])
    hf (by
      have h0 := ((hasDerivAt_id R).mul_const (cos φ)).smul_const (basis 0 : Space)
      have h1 := ((hasDerivAt_id R).mul_const (sin φ)).smul_const (basis 1 : Space)
      simpa [cylindricalPoint, Fin.sum_univ_three] using (h0.fun_add h1).add_const (Z • basis 2))
  simpa [Fin.sum_univ_three] using h

/-- The derivative of a function with respect to the azimuth. -/
lemma hasDerivAt_cylindricalPoint_azimuth {f : Space → ℝ}
    (hf : DifferentiableAt ℝ f (cylindricalPoint R φ Z)) :
    HasDerivAt (fun φ => f (cylindricalPoint R φ Z))
      (R * (cos φ * ∂[1] f (cylindricalPoint R φ Z) -
        sin φ * ∂[0] f (cylindricalPoint R φ Z))) φ := by
  have h := hasDerivAt_comp_curve (γ := fun φ => cylindricalPoint R φ Z)
    (a := ![-(R * sin φ), R * cos φ, 0]) hf (by
      have h0 := ((hasDerivAt_cos φ).const_mul R).smul_const (basis 0 : Space)
      have h1 := ((hasDerivAt_sin φ).const_mul R).smul_const (basis 1 : Space)
      simpa [cylindricalPoint, Fin.sum_univ_three] using (h0.fun_add h1).add_const (Z • basis 2))
  refine h.congr_deriv ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The derivative of a function with respect to the axial coordinate. -/
lemma hasDerivAt_cylindricalPoint_axial {f : Space → ℝ}
    (hf : DifferentiableAt ℝ f (cylindricalPoint R φ Z)) :
    HasDerivAt (fun Z => f (cylindricalPoint R φ Z)) (∂[2] f (cylindricalPoint R φ Z)) Z := by
  have h := hasDerivAt_comp_curve (γ := fun Z => cylindricalPoint R φ Z) (a := ![0, 0, 1]) hf (by
      have h0 := (hasDerivAt_id Z).smul_const (basis 2 : Space)
      simpa [cylindricalPoint, Fin.sum_univ_three] using
        h0.const_add ((R * cos φ) • basis 0 + (R * sin φ) • basis 1))
  simpa [Fin.sum_univ_three] using h

/-!

## C. The gradient

-/

/-- The gradient in cylindrical coordinates,
`∇ f = ∂f/∂R e_R + (1/R) ∂f/∂φ e_φ + ∂f/∂Z e_Z`. -/
lemma grad_cylindrical {f : Space → ℝ} (hR : R ≠ 0)
    (hf : DifferentiableAt ℝ f (cylindricalPoint R φ Z)) :
    (∇ f) (cylindricalPoint R φ Z) =
      _root_.deriv (fun R => f (cylindricalPoint R φ Z)) R • radialUnit φ +
        (1 / R * _root_.deriv (fun φ => f (cylindricalPoint R φ Z)) φ) • azimuthalUnit φ +
          _root_.deriv (fun Z => f (cylindricalPoint R φ Z)) Z • axialUnit := by
  have h := sin_sq_add_cos_sq φ
  rw [(hasDerivAt_cylindricalPoint_radius hf).deriv, (hasDerivAt_cylindricalPoint_azimuth hf).deriv,
    (hasDerivAt_cylindricalPoint_axial hf).deriv, ← mul_assoc, one_div, inv_mul_cancel₀ hR, one_mul]
  ext i
  fin_cases i <;>
  simp [Space.grad_apply, radialUnit, azimuthalUnit, axialUnit]
  · linear_combination -∂[0] f (cylindricalPoint R φ Z) * h
  · linear_combination -∂[1] f (cylindricalPoint R φ Z) * h

/-!

## D. The divergence and the curl

-/

variable {v : Space → EuclideanSpace ℝ (Fin 3)}

/-- The radial component of a vector field at the point with given cylindrical coordinates. -/
noncomputable def radialComponent (v : Space → EuclideanSpace ℝ (Fin 3)) (R φ Z : ℝ) : ℝ :=
  ⟪radialUnit φ, v (cylindricalPoint R φ Z)⟫_ℝ

/-- The azimuthal component of a vector field at the point with given cylindrical coordinates. -/
noncomputable def azimuthalComponent (v : Space → EuclideanSpace ℝ (Fin 3)) (R φ Z : ℝ) : ℝ :=
  ⟪azimuthalUnit φ, v (cylindricalPoint R φ Z)⟫_ℝ

/-- The axial component of a vector field at the point with given cylindrical coordinates. -/
noncomputable def axialComponent (v : Space → EuclideanSpace ℝ (Fin 3)) (R φ Z : ℝ) : ℝ :=
  ⟪axialUnit, v (cylindricalPoint R φ Z)⟫_ℝ

/-- The radial component is `cos φ v_x + sin φ v_y`. -/
private lemma radialComponent_eq (R φ Z : ℝ) : radialComponent v R φ Z =
    cos φ * v (cylindricalPoint R φ Z) 0 + sin φ * v (cylindricalPoint R φ Z) 1 := by
  simp [radialComponent, inner_eq_three, radialUnit]

/-- The azimuthal component is `cos φ v_y - sin φ v_x`. -/
private lemma azimuthalComponent_eq (R φ Z : ℝ) : azimuthalComponent v R φ Z =
    cos φ * v (cylindricalPoint R φ Z) 1 - sin φ * v (cylindricalPoint R φ Z) 0 := by
  simp [azimuthalComponent, inner_eq_three, azimuthalUnit]
  ring

/-- The axial component is the third Cartesian component. -/
private lemma axialComponent_eq (R φ Z : ℝ) : axialComponent v R φ Z =
    v (cylindricalPoint R φ Z) 2 := by
  simp [axialComponent, inner_eq_three, axialUnit]

/-- The divergence in cylindrical coordinates,
`∇ ⬝ v = ∂v_R/∂R + v_R / R + (1/R) ∂v_φ/∂φ + ∂v_Z/∂Z`. -/
lemma div_cylindrical (hR : R ≠ 0) (hv : DifferentiableAt ℝ v (cylindricalPoint R φ Z)) :
    (∇ ⬝ v) (cylindricalPoint R φ Z) =
      _root_.deriv (fun R => radialComponent v R φ Z) R + radialComponent v R φ Z / R +
        1 / R * _root_.deriv (fun φ => azimuthalComponent v R φ Z) φ +
          _root_.deriv (fun Z => axialComponent v R φ Z) Z := by
  have h := sin_sq_add_cos_sq φ
  have hi (i : Fin 3) : DifferentiableAt ℝ (fun x => v x i) (cylindricalPoint R φ Z) := by
    fun_prop
  simp only [radialComponent_eq, azimuthalComponent_eq, axialComponent_eq]
  rw [(((hasDerivAt_cylindricalPoint_radius (hi 0)).const_mul (cos φ)).fun_add
      ((hasDerivAt_cylindricalPoint_radius (hi 1)).const_mul (sin φ))).deriv,
    (((hasDerivAt_cos φ).fun_mul (hasDerivAt_cylindricalPoint_azimuth (hi 1))).fun_sub
      ((hasDerivAt_sin φ).fun_mul (hasDerivAt_cylindricalPoint_azimuth (hi 0)))).deriv,
    (hasDerivAt_cylindricalPoint_axial (hi 2)).deriv]
  simp only [Space.div, Fin.sum_univ_three]
  field_simp
  linear_combination -R * (∂[0] (fun x => v x 0) (cylindricalPoint R φ Z) +
    ∂[1] (fun x => v x 1) (cylindricalPoint R φ Z)) * h

/-- The curl in cylindrical coordinates. The components are
`(1/R) ∂v_Z/∂φ - ∂v_φ/∂Z` along `e_R`, `∂v_R/∂Z - ∂v_Z/∂R` along `e_φ` and
`∂v_φ/∂R + v_φ / R - (1/R) ∂v_R/∂φ` along `e_Z`. -/
lemma curl_cylindrical (hR : R ≠ 0) (hv : DifferentiableAt ℝ v (cylindricalPoint R φ Z)) :
    (∇ ⨯ v) (cylindricalPoint R φ Z) =
      (1 / R * _root_.deriv (fun φ => axialComponent v R φ Z) φ -
          _root_.deriv (fun Z => azimuthalComponent v R φ Z) Z) • radialUnit φ +
        (_root_.deriv (fun Z => radialComponent v R φ Z) Z -
          _root_.deriv (fun R => axialComponent v R φ Z) R) • azimuthalUnit φ +
        (_root_.deriv (fun R => azimuthalComponent v R φ Z) R + azimuthalComponent v R φ Z / R -
          1 / R * _root_.deriv (fun φ => radialComponent v R φ Z) φ) • axialUnit := by
  have h := sin_sq_add_cos_sq φ
  have hi (i : Fin 3) : DifferentiableAt ℝ (fun x => v x i) (cylindricalPoint R φ Z) := by
    fun_prop
  simp only [radialComponent_eq, azimuthalComponent_eq, axialComponent_eq]
  rw [(hasDerivAt_cylindricalPoint_azimuth (hi 2)).deriv,
    (((hasDerivAt_cylindricalPoint_axial (hi 1)).const_mul (cos φ)).fun_sub
      ((hasDerivAt_cylindricalPoint_axial (hi 0)).const_mul (sin φ))).deriv,
    (((hasDerivAt_cylindricalPoint_axial (hi 0)).const_mul (cos φ)).fun_add
      ((hasDerivAt_cylindricalPoint_axial (hi 1)).const_mul (sin φ))).deriv,
    (hasDerivAt_cylindricalPoint_radius (hi 2)).deriv,
    (((hasDerivAt_cylindricalPoint_radius (hi 1)).const_mul (cos φ)).fun_sub
      ((hasDerivAt_cylindricalPoint_radius (hi 0)).const_mul (sin φ))).deriv,
    (((hasDerivAt_cos φ).fun_mul (hasDerivAt_cylindricalPoint_azimuth (hi 0))).fun_add
      ((hasDerivAt_sin φ).fun_mul (hasDerivAt_cylindricalPoint_azimuth (hi 1)))).deriv]
  set p := cylindricalPoint R φ Z
  ext i
  fin_cases i <;>
  simp [Space.curl, radialUnit, azimuthalUnit, axialUnit]
  · field_simp
    linear_combination (∂[2] (fun x => v x 1) p - ∂[1] (fun x => v x 2) p) * h
  · field_simp
    linear_combination (∂[0] (fun x => v x 2) p - ∂[2] (fun x => v x 0) p) * h
  · field_simp
    linear_combination R * (∂[1] (fun x => v x 0) p - ∂[0] (fun x => v x 1) p) * h

/-!

## E. Regularity on the axis

-/

/-- The points with `R = 0` do not depend on `φ`. -/
lemma cylindricalPoint_zero (φ Z : ℝ) : cylindricalPoint 0 φ Z = Z • basis 2 := by
  simp [cylindricalPoint]

/-- The point with given cylindrical coordinates depends continuously on the radius. -/
private lemma continuous_cylindricalPoint_radius (φ Z : ℝ) :
    Continuous fun R => cylindricalPoint R φ Z :=
  (((continuous_mul_const _).smul continuous_const).add
    ((continuous_mul_const _).smul continuous_const)).add continuous_const

/-- A vector field that is continuous on the axis and has radial and azimuthal components that do
not depend on `φ` is parallel to the axis at the points of the axis. -/
lemma inner_axis_eq_zero_of_axisymmetric (hv : ContinuousAt v (Z • basis 2))
    (hr : ∀ R φ, 0 < R → radialComponent v R φ Z = radialComponent v R 0 Z) :
    v (Z • basis 2) 0 = 0 ∧ v (Z • basis 2) 1 = 0 := by
  have hlim (φ : ℝ) : Filter.Tendsto (fun R => radialComponent v R φ Z) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ⟪radialUnit φ, v (Z • basis 2)⟫_ℝ) := by
    have h1 : ContinuousAt (fun R => v (cylindricalPoint R φ Z)) 0 := by
      refine ContinuousAt.comp (g := v) ?_ (continuous_cylindricalPoint_radius φ Z).continuousAt
      rwa [cylindricalPoint_zero]
    have h2 : ContinuousAt (fun R => radialComponent v R φ Z) 0 :=
      ContinuousAt.inner continuousAt_const h1
    have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [radialComponent, cylindricalPoint_zero] at h3
  have heq (φ : ℝ) : ⟪radialUnit φ, v (Z • basis 2)⟫_ℝ = ⟪radialUnit 0, v (Z • basis 2)⟫_ℝ := by
    refine tendsto_nhds_unique ((hlim φ).congr' ?_) (hlim 0)
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact hr R φ hR
  have h1 := heq Real.pi
  have h2 := heq (Real.pi / 2)
  simp [inner_eq_three, radialUnit] at h1 h2
  constructor <;> linarith

/-- A differentiable function that does not depend on `φ` has a gradient parallel to the axis at the
points of the axis. -/
lemma deriv_axis_eq_zero_of_axisymmetric {f : Space → ℝ} (hf : DifferentiableAt ℝ f (Z • basis 2))
    (hs : ∀ R φ, f (cylindricalPoint R φ Z) = f (cylindricalPoint R 0 Z)) :
    ∂[0] f (Z • basis 2) = 0 ∧ ∂[1] f (Z • basis 2) = 0 := by
  have hd (φ : ℝ) := hasDerivAt_cylindricalPoint_radius (R := 0) (φ := φ) (Z := Z)
    (by rwa [cylindricalPoint_zero])
  simp only [cylindricalPoint_zero, hs] at hd
  have h1 := (hd Real.pi).unique (hd 0)
  have h2 := (hd (Real.pi / 2)).unique (hd 0)
  simp at h1 h2
  constructor <;> linarith

end Space
