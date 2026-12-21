/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
/-!

# Linear maps with symmetry about an axis

The parallel, perpendicular and cross-product coefficients of a linear map.

## i. Overview

The relation between the fluxes and the forces in a magnetized plasma is a linear map of vectors
that has the symmetry of the magnetic field, the rotations about the direction `b` of the field.
Such a map has three coefficients. A parallel coefficient multiplies the component along `b`, a
perpendicular coefficient multiplies the component across `b`, and a third coefficient multiplies
the cross product with `b`. Transport of the third kind is perpendicular to both the force and the
field.

## ii. Key results

- `Space.rotation` : The rotation about an axis.
- `Space.axisymmetricMap` : The linear map with three given coefficients.
- `Space.commute_rotation_iff` : A linear map commutes with the rotations about `b` if and only if
  it has this form.

## iii. Table of contents

- A. Rotations
- B. The classification

## iv. References

* S. I. Braginskii, Transport processes in a plasma, in Reviews of Plasma Physics, Vol. 1,
  ed. M. A. Leontovich, Consultants Bureau, New York, 1965, §2, pages 215 to 217: the components
  `u_∥` and `u_⊥` on page 215, and the fluxes with parallel, perpendicular and `[h ×]` terms in
  equations (2.6) to (2.16). [ref: braginskii_1965]
-/

@[expose] public section

namespace Space

open InnerProductSpace Matrix

variable {b : EuclideanSpace ℝ (Fin 3)}

/-!

## A. Rotations

-/

/-- The rotation about the axis with the unit vector `b` through the angle `θ`. -/
noncomputable def rotation (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ⟪b, v⟫_ℝ • b + Real.cos θ • (v - ⟪b, v⟫_ℝ • b) + Real.sin θ • (b ⨯ₑ₃ v)

/-- The rotation fixes the axis. -/
lemma rotation_axis (hb : ‖b‖ = 1) (θ : ℝ) : rotation b θ b = b := by
  rw [rotation, real_inner_self_eq_norm_sq, hb, cross_self_eq_zero]
  simp

/-- The rotation of a vector perpendicular to the axis through a right angle. -/
lemma rotation_pi_div_two {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪b, v⟫_ℝ = 0) :
    rotation b (Real.pi / 2) v = b ⨯ₑ₃ v := by
  simp [rotation, hv]

/-- The rotation preserves lengths. -/
lemma norm_rotation (hb : ‖b‖ = 1) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotation b θ v‖ = ‖v‖ := by
  have h1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have h2 := Real.sin_sq_add_cos_sq θ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have h3 : ⟪b, b ⨯ₑ₃ v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left_self]
  have h4 : ⟪v, b ⨯ₑ₃ v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right_self]
  have h5 : ⟪b ⨯ₑ₃ v, b ⨯ₑ₃ v⟫_ℝ = ⟪v, v⟫_ℝ - ⟪b, v⟫_ℝ ^ 2 := by
    rw [inner_cross_cross, h1, real_inner_comm b v]
    ring
  simp only [rotation, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h1, h3, h4, h5, inner_cross_left_self,
    inner_cross_right_self, real_inner_comm b v]
  linear_combination (⟪v, v⟫_ℝ - ⟪b, v⟫_ℝ ^ 2) * h2

/-!

## B. The classification

-/

/-- The linear map with the coefficient `α` along `b`, the coefficient `β` across `b` and the
coefficient `γ` of the cross product with `b`. -/
noncomputable def axisymmetricMap (b : EuclideanSpace ℝ (Fin 3)) (α β γ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (α * ⟪b, v⟫_ℝ) • b + β • (v - ⟪b, v⟫_ℝ • b) + γ • (b ⨯ₑ₃ v)

/-- A linear map with three coefficients commutes with the rotations about the axis. -/
lemma axisymmetricMap_rotation (hb : ‖b‖ = 1) (α β γ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axisymmetricMap b α β γ (rotation b θ v) = rotation b θ (axisymmetricMap b α β γ v) := by
  have h1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have h3 : ⟪b, b ⨯ₑ₃ v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left_self]
  have h4 : b ⨯ₑ₃ (b ⨯ₑ₃ v) = ⟪b, v⟫_ℝ • b - v := by
    rw [cross_anticomm, cross_cross_eq, h1, one_smul, real_inner_comm b v, neg_sub]
  have h5 (x y z : EuclideanSpace ℝ (Fin 3)) : b ⨯ₑ₃ (x + y + z) =
      b ⨯ₑ₃ x + b ⨯ₑ₃ y + b ⨯ₑ₃ z := by simp [map_add]
  have h6 (x y : EuclideanSpace ℝ (Fin 3)) : b ⨯ₑ₃ (x - y) = b ⨯ₑ₃ x - b ⨯ₑ₃ y := by simp [map_sub]
  simp only [axisymmetricMap, rotation, h5, h6, cross_smul_right, cross_self_eq_zero, h4,
    inner_add_right, inner_sub_right, real_inner_smul_right, h1, h3]
  module

/-- The expansion of a vector in the orthonormal basis of two perpendicular unit vectors and their
cross product. -/
lemma eq_add_of_orthonormal {e : EuclideanSpace ℝ (Fin 3)} (hb : ⟪b, b⟫_ℝ = 1) (he : ⟪e, e⟫_ℝ = 1)
    (hbe : ⟪b, e⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪b, v⟫_ℝ • b + ⟪e, v⟫_ℝ • e + ⟪b ⨯ₑ₃ e, v⟫_ℝ • (b ⨯ₑ₃ e) := by
  have h1 : ⟪b, b ⨯ₑ₃ e⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left_self]
  have h2 : ⟪e, b ⨯ₑ₃ e⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right_self]
  have h3 : ⟪b ⨯ₑ₃ e, b ⨯ₑ₃ e⟫_ℝ = 1 := by
    rw [inner_cross_cross, hb, he, hbe]
    norm_num
  have h4 : ⟪e, b⟫_ℝ = 0 := by rw [real_inner_comm, hbe]
  rw [← sub_eq_zero]
  set d := v - (⟪b, v⟫_ℝ • b + ⟪e, v⟫_ℝ • e + ⟪b ⨯ₑ₃ e, v⟫_ℝ • (b ⨯ₑ₃ e)) with hd
  have hdb : ⟪d, b⟫_ℝ = 0 := by
    rw [hd, real_inner_comm]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hb, hbe, h1]
    ring
  have hde : ⟪d, e⟫_ℝ = 0 := by
    rw [hd, real_inner_comm]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, he, h4, h2]
    ring
  have hdf : ⟪d, b ⨯ₑ₃ e⟫_ℝ = 0 := by
    rw [hd, real_inner_comm]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h3, inner_cross_left_self,
      inner_cross_right_self]
    ring
  have h5 : (b ⨯ₑ₃ e) ⨯ₑ₃ d = 0 := by
    rw [cross_cross_eq, real_inner_comm d b, real_inner_comm d e, hdb, hde, zero_smul, zero_smul,
      sub_zero]
  have h6 := inner_cross_cross (b ⨯ₑ₃ e) d (b ⨯ₑ₃ e) d
  rw [h5, inner_zero_left, h3, hdf, mul_zero, sub_zero, one_mul] at h6
  exact inner_self_eq_zero.mp h6.symm

/-- There is a unit vector perpendicular to a given unit vector. -/
lemma exists_unit_inner_eq_zero (hb : ‖b‖ = 1) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ ⟪b, e⟫_ℝ = 0 := by
  have hfr : 0 < Module.finrank ℝ (ℝ ∙ b)ᗮ := by
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
    rw [finrank_span_singleton (by rw [← norm_ne_zero_iff, hb]; exact one_ne_zero),
      finrank_euclideanSpace_fin] at h2
    omega
  have : Nontrivial (ℝ ∙ b)ᗮ := Module.nontrivial_of_finrank_pos hfr
  obtain ⟨u, hu⟩ := exists_norm_eq (ℝ ∙ b)ᗮ zero_le_one
  exact ⟨u, hu, Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2⟩

/-- A linear map that commutes with the rotations about the axis `b` maps the axis to a multiple of
itself. -/
lemma apply_axis_of_commute_rotation (hb : ‖b‖ = 1)
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : ∀ θ v, L (rotation b θ v) = rotation b θ (L v)) : L b = ⟪b, L b⟫_ℝ • b := by
  have h2 := h Real.pi b
  rw [rotation_axis hb, rotation, Real.cos_pi, Real.sin_pi, zero_smul, add_zero] at h2
  have h3 : (2 : ℝ) • (L b - ⟪b, L b⟫_ℝ • b) = 0 := by
    have h4 := sub_eq_zero.mpr h2
    rw [← h4]
    module
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

/-- A linear map commutes with the rotations about the axis `b` if and only if it is determined by a
parallel, a perpendicular and a cross-product coefficient. -/
lemma commute_rotation_iff (hb : ‖b‖ = 1)
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (∀ θ v, L (rotation b θ v) = rotation b θ (L v)) ↔
      ∃ α β γ : ℝ, ∀ v, L v = axisymmetricMap b α β γ v := by
  constructor
  swap
  · rintro ⟨α, β, γ, h⟩ θ v
    rw [h, h, axisymmetricMap_rotation hb]
  intro h
  have h1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  -- The half turn shows that the image of the axis is parallel to the axis.
  have hLb := apply_axis_of_commute_rotation hb L h
  -- A unit vector perpendicular to the axis.
  obtain ⟨e, he, hbe⟩ := exists_unit_inner_eq_zero hb
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  -- The half turn shows that the image of `e` is perpendicular to the axis.
  have hbL : ⟪b, L e⟫_ℝ = 0 := by
    have h2 := congrArg (fun w => ⟪b, w⟫_ℝ) (h Real.pi e)
    have h3 : ⟪b, b ⨯ₑ₃ L e⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left_self]
    simp only [rotation, hbe, Real.cos_pi, Real.sin_pi, zero_smul, zero_add, sub_zero, add_zero,
      neg_smul, one_smul, map_neg, inner_neg_right, inner_add_right, inner_sub_right,
      real_inner_smul_right, h1] at h2
    linarith
  -- The vectors `b`, `e` and `b ⨯ e` are an orthonormal basis.
  have h7 : b ⨯ₑ₃ (b ⨯ₑ₃ e) = -e := by
    rw [cross_anticomm, cross_cross_eq, h1, one_smul, real_inner_comm b e, hbe, zero_smul, sub_zero]
  have hexp := eq_add_of_orthonormal h1 hee hbe
  obtain ⟨β, γ, hLe⟩ : ∃ β γ : ℝ, L e = β • e + γ • (b ⨯ₑ₃ e) := by
    refine ⟨⟪e, L e⟫_ℝ, ⟪b ⨯ₑ₃ e, L e⟫_ℝ, (hexp (L e)).trans ?_⟩
    rw [hbL, zero_smul, zero_add]
  have hLf : L (b ⨯ₑ₃ e) = b ⨯ₑ₃ L e := by
    have h2 := h (Real.pi / 2) e
    rwa [rotation_pi_div_two hbe, rotation_pi_div_two hbL] at h2
  have h8 (x y : EuclideanSpace ℝ (Fin 3)) : b ⨯ₑ₃ (x + y) = b ⨯ₑ₃ x + b ⨯ₑ₃ y := by simp [map_add]
  refine ⟨⟪b, L b⟫_ℝ, β, γ, fun v => ?_⟩
  obtain ⟨x, y, hv⟩ : ∃ x y : ℝ, v = ⟪b, v⟫_ℝ • b + x • e + y • (b ⨯ₑ₃ e) := ⟨_, _, hexp v⟩
  generalize ⟪b, L b⟫_ℝ = α at hLb
  rw [axisymmetricMap]
  generalize ⟪b, v⟫_ℝ = z at hv
  subst hv
  simp only [map_add, map_smul, hLf, hLb, hLe, h8, cross_smul_right, h7, cross_self_eq_zero]
  module

end Space
