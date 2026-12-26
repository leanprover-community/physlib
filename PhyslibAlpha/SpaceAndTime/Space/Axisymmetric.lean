/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.Cylindrical
public import Physlib.SpaceAndTime.Space.EuclideanGroup.Action
/-!

# Fields with rotational symmetry about an axis

Scalar and vector fields on space that are invariant under rotations about the `z` axis.

## i. Overview

A scalar field `f` is axisymmetric if `f (r • x) = f x` for every rotation `r` about the `z` axis,
and a vector field `v` is axisymmetric if `v (r • x) = r • v x`. The rotations are elements of the
rotation group `EuclideanGroup.RotationGroup 3`, which acts on `Space`.

In cylindrical coordinates the symmetry means that a scalar field, or the radial, azimuthal and
axial components of a vector field, do not depend on the azimuth `φ`. For differentiable fields it
is equivalent to a condition on the derivative `x ∂_y - y ∂_x` with respect to the azimuth. The
differentiability is needed there, because the derivative of a function that is not differentiable
is zero by convention.

The moment about the axis of a vector `v` at the position `x` is `x v_y - y v_x`. For the momentum
of a particle it is the angular momentum about the axis, and for the magnetic vector potential of an
axisymmetric field it is the poloidal flux function `R A_φ`.

## ii. Key results

- `Space.axialRotation` : The rotation about the `z` axis by a given angle.
- `Space.IsAxisymmetricScalar`, `Space.IsAxisymmetricVector` : Fields with rotational symmetry.
- `Space.isAxisymmetricScalar_iff_cylindricalPoint`,
  `Space.isAxisymmetricVector_iff_components` : The symmetry in cylindrical coordinates.
- `Space.isAxisymmetricScalar_iff_azimuthalDeriv`,
  `Space.isAxisymmetricVector_iff_azimuthalDeriv` : The symmetry of differentiable fields in terms
  of derivatives.
- `Space.axialMoment` : The moment of a vector about the axis.

## iii. Table of contents

- A. Rotations about the axis
- B. Axisymmetric fields
- C. The symmetry in cylindrical coordinates
- D. The derivative with respect to the azimuth
- E. The moment about the axis

## iv. References

* None.
-/

@[expose] public section

namespace Space

open InnerProductSpace Matrix Real EuclideanGroup

/-!

## A. Rotations about the axis

-/

/-- The rotation about the `z` axis by the angle `θ`. -/
noncomputable def axialRotation (θ : ℝ) : RotationGroup 3 :=
  specialOrthogonal.toRotation 3 ⟨!![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    have h := sin_sq_add_cos_sq θ
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [det_fin_three]
      linarith⟩

/-- The components of a vector rotated about the axis. -/
lemma axialRotation_linear_smul (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (axialRotation θ : EuclideanGroup 3).linear • v =
      !₂[cos θ * v 0 - sin θ * v 1, sin θ * v 0 + cos θ * v 1, v 2] := by
  change WithLp.toLp 2 (!![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1] *ᵥ v.ofLp) = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- A rotation about the axis adds its angle to the azimuth. -/
lemma axialRotation_smul_cylindricalPoint (θ R φ Z : ℝ) :
    axialRotation θ • cylindricalPoint R φ Z = cylindricalPoint R (φ + θ) Z := by
  ext i
  have h : (axialRotation θ : EuclideanGroup 3).translation = 0 := rfl
  rw [rotation_smul_eq, EuclideanGroup.smul_apply, axialRotation_linear_smul, h]
  fin_cases i <;> simp [cylindricalPoint, basis_apply, cos_add, sin_add] <;> ring

/-!

## B. Axisymmetric fields

-/

/-- The scalar field `f` is invariant under rotations about the `z` axis. -/
def IsAxisymmetricScalar (f : Space → ℝ) : Prop :=
  ∀ θ x, f (axialRotation θ • x) = f x

/-- The vector field `v` is invariant under rotations about the `z` axis: the vector at the rotated
point is the rotated vector. -/
def IsAxisymmetricVector (v : Space → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ θ x, v (axialRotation θ • x) = (axialRotation θ : EuclideanGroup 3).linear • v x

/-!

## C. The symmetry in cylindrical coordinates

-/

variable {f : Space → ℝ} {v : Space → EuclideanSpace ℝ (Fin 3)}

/-- A scalar field is axisymmetric if and only if it does not depend on the azimuth. -/
lemma isAxisymmetricScalar_iff_cylindricalPoint : IsAxisymmetricScalar f ↔
    ∀ R φ Z, f (cylindricalPoint R φ Z) = f (cylindricalPoint R 0 Z) := by
  constructor
  · intro h R φ Z
    rw [← h φ (cylindricalPoint R 0 Z), axialRotation_smul_cylindricalPoint, zero_add]
  · intro h θ x
    obtain ⟨R, φ, Z, -, rfl⟩ := exists_cylindricalPoint x
    rw [axialRotation_smul_cylindricalPoint, h, h R φ]

/-- A vector field is axisymmetric if and only if its radial, azimuthal and axial components do not
depend on the azimuth. -/
lemma isAxisymmetricVector_iff_components : IsAxisymmetricVector v ↔
    ∀ R φ Z, radialComponent v R φ Z = radialComponent v R 0 Z ∧
      azimuthalComponent v R φ Z = azimuthalComponent v R 0 Z ∧
      axialComponent v R φ Z = axialComponent v R 0 Z := by
  simp only [radialComponent, azimuthalComponent, axialComponent, inner_eq_three, radialUnit,
    azimuthalUnit, axialUnit]
  constructor
  · intro h R φ Z
    have h1 := h φ (cylindricalPoint R 0 Z)
    rw [axialRotation_smul_cylindricalPoint, zero_add, axialRotation_linear_smul] at h1
    have h2 := sin_sq_add_cos_sq φ
    rw [h1]
    simp only [cons_val_zero, cons_val_one, cons_val, zero_mul, add_zero, cos_zero, sin_zero,
      one_mul, neg_mul, neg_zero, zero_add, and_true]
    constructor
    · linear_combination v (cylindricalPoint R 0 Z) 0 * h2
    · linear_combination v (cylindricalPoint R 0 Z) 1 * h2
  · intro h θ x
    obtain ⟨R, φ, Z, -, rfl⟩ := exists_cylindricalPoint x
    obtain ⟨h1, h2, h3⟩ := h R φ Z
    obtain ⟨k1, k2, k3⟩ := h R (φ + θ) Z
    rw [← h1] at k1
    rw [← h2] at k2
    rw [← h3] at k3
    rw [axialRotation_smul_cylindricalPoint, axialRotation_linear_smul]
    simp at k1 k2 k3
    have h4 := sin_sq_add_cos_sq (φ + θ)
    have h5 := sin_sq_add_cos_sq φ
    have hc : cos θ = cos (φ + θ) * cos φ + sin (φ + θ) * sin φ := by
      rw [← cos_sub, add_sub_cancel_left]
    have hs : sin θ = sin (φ + θ) * cos φ - cos (φ + θ) * sin φ := by
      rw [← sin_sub, add_sub_cancel_left]
    refine ext_three ?_ ?_ ?_
    · simp [hc, hs]
      linear_combination cos (φ + θ) * k1 - sin (φ + θ) * k2 -
        v (cylindricalPoint R (φ + θ) Z) 0 * h4
    · simp [hc, hs]
      linear_combination sin (φ + θ) * k1 + cos (φ + θ) * k2 -
        v (cylindricalPoint R (φ + θ) Z) 1 * h4
    · simpa using k3

/-!

## D. The derivative with respect to the azimuth

-/

/-- The derivative `x ∂_y f - y ∂_x f` of a function with respect to the azimuth. -/
noncomputable def azimuthalDeriv (f : Space → ℝ) (x : Space) : ℝ :=
  x 0 * ∂[1] f x - x 1 * ∂[0] f x

/-- `azimuthalDeriv` is the derivative with respect to the cylindrical coordinate `φ`. -/
lemma hasDerivAt_azimuthalDeriv {R φ Z : ℝ} (hf : DifferentiableAt ℝ f (cylindricalPoint R φ Z)) :
    HasDerivAt (fun φ => f (cylindricalPoint R φ Z))
      (azimuthalDeriv f (cylindricalPoint R φ Z)) φ := by
  refine (hasDerivAt_cylindricalPoint_azimuth hf).congr_deriv ?_
  simp [azimuthalDeriv, cylindricalPoint, basis_apply]
  ring

/-- A differentiable scalar field is axisymmetric if and only if its derivative with respect to the
azimuth vanishes. -/
lemma isAxisymmetricScalar_iff_azimuthalDeriv (hf : Differentiable ℝ f) :
    IsAxisymmetricScalar f ↔ ∀ x, azimuthalDeriv f x = 0 := by
  rw [isAxisymmetricScalar_iff_cylindricalPoint]
  constructor
  · intro h x
    obtain ⟨R, φ, Z, -, rfl⟩ := exists_cylindricalPoint x
    have h1 := hasDerivAt_azimuthalDeriv (hf (cylindricalPoint R φ Z))
    simp only [h R _ Z] at h1
    rw [h1.unique (hasDerivAt_const _ _)]
  · intro h R φ Z
    exact is_const_of_deriv_eq_zero
      (fun φ => (hasDerivAt_azimuthalDeriv (hf (cylindricalPoint R φ Z))).differentiableAt)
      (fun φ => (hasDerivAt_azimuthalDeriv (hf _)).deriv.trans (h _)) φ 0

/-- A differentiable vector field is axisymmetric if and only if its Cartesian components rotate
with the azimuth: `∂_φ v_x = -v_y`, `∂_φ v_y = v_x` and `∂_φ v_z = 0`. -/
lemma isAxisymmetricVector_iff_azimuthalDeriv (hv : Differentiable ℝ v) :
    IsAxisymmetricVector v ↔ ∀ x, azimuthalDeriv (fun x => v x 0) x = -v x 1 ∧
      azimuthalDeriv (fun x => v x 1) x = v x 0 ∧ azimuthalDeriv (fun x => v x 2) x = 0 := by
  have hd (i : Fin 3) (R φ Z : ℝ) := hasDerivAt_azimuthalDeriv (f := fun x => v x i) (R := R)
    (φ := φ) (Z := Z) (by fun_prop)
  constructor
  · intro h x
    obtain ⟨R, φ, Z, -, rfl⟩ := exists_cylindricalPoint x
    obtain ⟨w, h1⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), ∀ φ, v (cylindricalPoint R φ Z) =
        !₂[cos φ * w 0 - sin φ * w 1, sin φ * w 0 + cos φ * w 1, w 2] :=
      ⟨v (cylindricalPoint R 0 Z), fun φ => by
        rw [← axialRotation_linear_smul, ← h, axialRotation_smul_cylindricalPoint, zero_add]⟩
    have h2 := hd 0 R φ Z
    have h3 := hd 1 R φ Z
    have h4 := hd 2 R φ Z
    simp [h1] at h2 h3 h4
    have hc (a : ℝ) := (hasDerivAt_cos φ).mul_const a
    have hs (a : ℝ) := (hasDerivAt_sin φ).mul_const a
    refine ⟨?_, ?_, h4.unique (hasDerivAt_const _ _)⟩
    · rw [h2.unique ((hc _).fun_sub (hs _)), h1]
      simp only [neg_mul, cons_val_one, cons_val_zero, neg_add_rev]
      ring
    · rw [h3.unique ((hs _).fun_add (hc _)), h1]
      simp only [neg_mul, cons_val_zero]
      ring
  · intro h
    rw [isAxisymmetricVector_iff_components]
    intro R φ Z
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp only [(h _).1] at h0
    simp only [(h _).2.1] at h1
    simp only [(h _).2.2] at h2
    have hconst {g : ℝ → ℝ} (hg : ∀ φ, HasDerivAt g 0 φ) : g φ = g 0 :=
      is_const_of_deriv_eq_zero (fun φ => (hg φ).differentiableAt) (fun φ => (hg φ).deriv) φ 0
    simp only [radialComponent, azimuthalComponent, axialComponent, inner_eq_three, radialUnit,
      azimuthalUnit, axialUnit]
    refine ⟨?_, ?_, by simpa using hconst (h2 R · Z)⟩
    · have h3 := hconst fun φ => (((hasDerivAt_cos φ).fun_mul (h0 R φ Z)).fun_add
        ((hasDerivAt_sin φ).fun_mul (h1 R φ Z))).congr_deriv (by ring)
      simpa using h3
    · have h3 := hconst fun φ => (((hasDerivAt_sin φ).fun_neg.fun_mul (h0 R φ Z)).fun_add
        ((hasDerivAt_cos φ).fun_mul (h1 R φ Z))).congr_deriv (by ring)
      simpa using h3

/-!

## E. The moment about the axis

-/

/-- The moment `x v_y - y v_x` of a vector `v` at the position `x` about the `z` axis. -/
noncomputable def axialMoment (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * v 1 - x 1 * v 0

/-- The moment about the axis is the axial component of the cross product of the position and the
vector. -/
lemma axialMoment_eq_cross (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    axialMoment x v = ((x -ᵥ (0 : Space)) ⨯ₑ₃ v) 2 := by
  rw [axialMoment, cross_apply_two]
  simp

/-- The moment about the axis of a vector field is the product of the distance `R` from the axis and
the azimuthal component. -/
lemma axialMoment_cylindricalPoint (R φ Z : ℝ) :
    axialMoment (cylindricalPoint R φ Z) (v (cylindricalPoint R φ Z)) =
      R * azimuthalComponent v R φ Z := by
  simp [axialMoment, azimuthalComponent, inner_eq_three, azimuthalUnit]
  simp [cylindricalPoint, basis_apply]
  ring

/-- The moment about the axis of an axisymmetric vector field is an axisymmetric scalar field. -/
lemma IsAxisymmetricVector.axialMoment (h : IsAxisymmetricVector v) :
    IsAxisymmetricScalar fun x => axialMoment x (v x) := by
  rw [isAxisymmetricScalar_iff_cylindricalPoint]
  intro R φ Z
  rw [axialMoment_cylindricalPoint, axialMoment_cylindricalPoint,
    (isAxisymmetricVector_iff_components.mp h R φ Z).2.1]

/-- The moment about the axis is at most the product of the distance from the axis and the length of
the vector. -/
lemma abs_axialMoment_le (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    |axialMoment x v| ≤ √(x 0 ^ 2 + x 1 ^ 2) * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    axialMoment]
  nlinarith [sq_nonneg (x 0 * v 0 + x 1 * v 1), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (v 2)),
    mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (v 2))]

end Space
