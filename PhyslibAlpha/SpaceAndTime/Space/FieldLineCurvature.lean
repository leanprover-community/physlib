/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# The curvature of field lines

The curvature of the lines of a vector field and its relation to the curl.

## i. Overview

The lines of a vector field `B` have the curvature `κ = (b ⬝ ∇) b`, where `b = B / |B|` is the
direction of the field. The curvature points towards the center of curvature, and its magnitude is
the inverse of the radius of curvature. For a field of unit vectors `κ = (∇ ⨯ b) ⨯ b`.

In a magnetic field the curvature causes a drift of charged particles, and it enters the energy of
displacements of a conducting fluid.

## ii. Key results

- `Space.fieldLineCurvature` : The curvature of the field lines.
- `Space.curl_cross_self_apply` : The vector `(∇ ⨯ v) ⨯ v` for any vector field.
- `Space.fieldLineCurvature_eq` : The curvature in terms of the curl of the direction.
- `Space.inner_fieldLineCurvature` : The curvature in terms of the field `B`.

## iii. Table of contents

- A. The derivative of a vector field along itself
- B. The curvature

## iv. References

* None.
-/

@[expose] public section

namespace Space

open Space InnerProductSpace Matrix

variable {B : Space → EuclideanSpace ℝ (Fin 3)}

/-!

## A. The derivative of a vector field along itself

-/

/-- The gradient of half the square of a vector field. -/
lemma deriv_inner_self_div_two {v : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    ∂[i] (fun x => ⟪v x, v x⟫_ℝ / 2) x = ∑ j, v x j * ∂[i] (fun x => v x j) x := by
  have hvi (i : Fin 3) : DifferentiableAt ℝ (fun x => v x i) x := by fun_prop
  have h := (((((hvi 0).hasFDerivAt.mul (hvi 0).hasFDerivAt).fun_add
    ((hvi 1).hasFDerivAt.mul (hvi 1).hasFDerivAt)).fun_add
      ((hvi 2).hasFDerivAt.mul (hvi 2).hasFDerivAt)).mul_const 2⁻¹)
  have hin (y : Space) : ⟪v y, v y⟫_ℝ = v y 0 * v y 0 + v y 1 * v y 1 + v y 2 * v y 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  simp only [hin, div_eq_mul_inv, Space.deriv_eq]
  refine (congrArg (fun L => L (basis i)) h.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- The vector `(∇ ⨯ v) ⨯ v` is the difference of the derivative of `v` along itself and the
gradient of `|v|² / 2`. For the magnetic field, after division by `μ₀`, the first term is the
tension of the field lines and the second is the gradient of the magnetic pressure. -/
lemma curl_cross_self_apply {v : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    ((∇ ⨯ v) x ⨯ₑ₃ v x) i =
      ∑ j, v x j * ∂[j] (fun x => v x i) x - ∂[i] (fun x => ⟪v x, v x⟫_ℝ / 2) x := by
  rw [cross_anticomm, PiLp.neg_apply, cross_curl_apply, deriv_inner_self_div_two hv]
  ring

/-!

## B. The curvature

-/

/-- The curvature `κ = (b ⬝ ∇) b` of the field lines, where `b = B / |B|`. -/
noncomputable def fieldLineCurvature (B : Space → EuclideanSpace ℝ (Fin 3)) (x : Space) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∑ j, ‖B x‖⁻¹ * B x j * ∂[j] (fun x => ‖B x‖⁻¹ * B x i) x

/-- For a vector `w` perpendicular to the field, `w ⬝ κ = w ⬝ (B ⬝ ∇) B / B²`. -/
lemma inner_fieldLineCurvature {x : Space} (hB : DifferentiableAt ℝ B x) (hB0 : B x ≠ 0)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : ⟪w, B x⟫_ℝ = 0) :
    ⟪w, fieldLineCurvature B x⟫_ℝ * ‖B x‖ ^ 2 =
      ∑ i, w i * ∑ j, B x j * ∂[j] (fun x => B x i) x := by
  have hn : DifferentiableAt ℝ (fun x => ‖B x‖⁻¹) x := (hB.norm ℝ hB0).fun_inv (norm_ne_zero_iff.mpr
    hB0)
  have hBi (i : Fin 3) : DifferentiableAt ℝ (fun x => B x i) x := by fun_prop
  have hd (i j : Fin 3) : ∂[j] (fun x => ‖B x‖⁻¹ * B x i) x =
      ‖B x‖⁻¹ * ∂[j] (fun x => B x i) x + B x i * ∂[j] (fun x => ‖B x‖⁻¹) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul hn (hBi i)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have h0 : ‖B x‖ ≠ 0 := norm_ne_zero_iff.mpr hB0
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hw
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fieldLineCurvature, hd,
    Fin.sum_univ_three]
  generalize ∂[0] (fun x => ‖B x‖⁻¹) x = d₀
  generalize ∂[1] (fun x => ‖B x‖⁻¹) x = d₁
  generalize ∂[2] (fun x => ‖B x‖⁻¹) x = d₂
  generalize ‖B x‖ = β at *
  field_simp
  linear_combination β * (B x 0 * d₀ + B x 1 * d₁ + B x 2 * d₂) * hw

/-- The curvature of the field lines is `(∇ ⨯ b) ⨯ b` for a field `b` of unit vectors. -/
lemma fieldLineCurvature_eq {b : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hb : DifferentiableAt ℝ b x) (hunit : ∀ y, ‖b y‖ = 1) :
    fieldLineCurvature b x = (∇ ⨯ b) x ⨯ₑ₃ b x := by
  ext i
  rw [curl_cross_self_apply hb]
  simp [fieldLineCurvature, hunit, Space.deriv_const]

/-- The curl of a field `b` of unit vectors has the part `b ⨯ (b ⬝ ∇) b` perpendicular to `b`. -/
lemma curl_direction_eq {b : Space → EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hb : DifferentiableAt ℝ b x) (hunit : ∀ y, ‖b y‖ = 1) :
    (∇ ⨯ b) x = ⟪b x, (∇ ⨯ b) x⟫_ℝ • b x + b x ⨯ₑ₃ fieldLineCurvature b x := by
  rw [fieldLineCurvature_eq hb hunit, Space.cross_anticomm (b x), cross_cross_eq,
    real_inner_self_eq_norm_sq, hunit, real_inner_comm]
  module

end Space
