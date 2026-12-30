/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.SpaceAndTime.Space.EuclideanGroup.Action
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
public import PhyslibAlpha.SpaceAndTime.Space.EuclideanGroup.Isometry

/-!

# Linear transformations of time and space

The invertible linear transformations of time and space, and the group of rotations among them.

## i. Overview

Two inertial frames with a common origin of time and space assign coordinates `(t, x)` and
`(t', x')` to the same event. If uniform motion in one frame is uniform motion in the other, then
the coordinates are related by an invertible linear transformation. This module introduces these
transformations. The velocity between the two frames is read off from the image of the event
`unitTime`, which lies on the path of a body at rest.

Rotations of space are transformations which keep the time.

## ii. Key results

- `LinearFrameTransformation` : The invertible linear transformations of time and space.
- `LinearFrameTransformation.unitTime` : An event on the path of a body at rest at the origin.
- `LinearFrameTransformation.ofIsometry` : A linear isometry of space, keeping the time.
- `LinearFrameTransformation.rotationSubgroup` : The group of rotations of space.

## iii. Table of contents

- A. Linear transformations of time and space
  - A.1. The unit of time
  - A.2. Isometries of space
- B. The group of rotations

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Section 3.
  <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]

-/

@[expose] public section

/-!

## A. Linear transformations of time and space

-/

/-- The invertible linear transformations of time and space. The transformations between the
coordinates of two inertial frames with a common origin are of this kind, but not every such
transformation relates two inertial frames. -/
abbrev LinearFrameTransformation (d : ℕ := 3) : Type :=
  (TimeAndSpace d) ≃ₗ[ℝ] (TimeAndSpace d)

namespace LinearFrameTransformation

variable {d : ℕ}

/-!

### A.1. The unit of time

-/

/-- The event at the origin of space one unit of time after the origin of time. A body at rest at
the origin passes through it. If a transformation takes it to `(h, u)` with `h ≠ 0`, then this body
moves with the velocity `h⁻¹ • u` in the new frame. The number `h` is called the time dilation
factor of the transformation. -/
def unitTime : TimeAndSpace d := (1, 0)

@[simp]
lemma unitTime_fst : (unitTime : TimeAndSpace d).1 = 1 := rfl

@[simp]
lemma unitTime_snd : (unitTime : TimeAndSpace d).2 = 0 := rfl

lemma eq_smul_unitTime_add (p : TimeAndSpace d) : p = p.1.val • unitTime + (0, p.2) := by
  ext <;> simp

lemma inv_apply_apply (L : LinearFrameTransformation d) (p : TimeAndSpace d) :
    L⁻¹ (L p) = p := L.symm_apply_apply p

lemma apply_inv_apply (L : LinearFrameTransformation d) (p : TimeAndSpace d) :
    L (L⁻¹ p) = p := L.apply_symm_apply p

/-!

### A.2. Isometries of space

-/

/-- A linear isometry of space, as a transformation of time and space which keeps the time. -/
def ofIsometry (R : Space d ≃ₗᵢ[ℝ] Space d) : LinearFrameTransformation d :=
  (LinearEquiv.refl ℝ Time).prodCongr R.toLinearEquiv

@[simp]
lemma ofIsometry_apply (R : Space d ≃ₗᵢ[ℝ] Space d) (p : TimeAndSpace d) :
    ofIsometry R p = (p.1, R p.2) := rfl

lemma ofIsometry_unitTime (R : Space d ≃ₗᵢ[ℝ] Space d) : ofIsometry R unitTime = unitTime := by
  ext <;> simp

/-- An isometry of space has the same determinant on time and space as on space. -/
lemma det_ofIsometry (R : Space d ≃ₗᵢ[ℝ] Space d) :
    LinearEquiv.det (ofIsometry R) = LinearEquiv.det R.toLinearEquiv := by
  have h : (ofIsometry R : (TimeAndSpace d) →ₗ[ℝ] (TimeAndSpace d)) =
      LinearMap.prodMap LinearMap.id R.toLinearMap := rfl
  rw [← Units.val_inj, LinearEquiv.coe_det, LinearEquiv.coe_det, h, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul]

lemma det_ofIsometry_eq_one_iff (R : Space d ≃ₗᵢ[ℝ] Space d) :
    LinearEquiv.det (ofIsometry R) = 1 ↔ LinearMap.det R.toLinearMap = 1 := by
  rw [det_ofIsometry, ← Units.val_inj, LinearEquiv.coe_det, Units.val_one]

/-- A transformation which preserves the unit of time of a body at rest, the simultaneity with the
origin and the lengths of simultaneous displacements is an isometry of space. -/
lemma exists_eq_ofIsometry {L : LinearFrameTransformation d} (h0 : L unitTime = unitTime)
    (h1 : ∀ x : Space d, (L (0, x)).1 = 0) (h2 : ∀ x : Space d, ‖(L (0, x)).2‖ = ‖x‖) :
    ∃ R : Space d ≃ₗᵢ[ℝ] Space d, L = ofIsometry R := by
  let f : Space d →ₗᵢ[ℝ] Space d :=
    { toLinearMap := LinearMap.snd ℝ Time (Space d) ∘ₗ
        (L : (TimeAndSpace d) →ₗ[ℝ] (TimeAndSpace d)) ∘ₗ LinearMap.inr ℝ Time (Space d)
      norm_map' := h2 }
  refine ⟨f.toLinearIsometryEquiv rfl, LinearEquiv.ext fun p => ?_⟩
  have h4 : L (0, p.2) = (0, f p.2) := Prod.ext (h1 _) rfl
  conv_lhs => rw [eq_smul_unitTime_add p, map_add, map_smul, h0, h4]
  ext <;> simp

/-!

## B. The group of rotations

-/

/-- The group of rotations of space, which keep the time. -/
def rotationSubgroup (d : ℕ) : Subgroup (LinearFrameTransformation d) where
  carrier := {L | ∃ g : EuclideanGroup.RotationGroup d, ∀ t x, L (t, x) = (t, g • x)}
  one_mem' := ⟨1, fun t x => by rw [one_smul]; rfl⟩
  mul_mem' := by
    rintro L M ⟨g, hg⟩ ⟨k, hk⟩
    exact ⟨g * k, fun t x => by rw [mul_apply_eq_comp, hk, hg, mul_smul]⟩
  inv_mem' := by
    rintro L ⟨g, hg⟩
    refine ⟨g⁻¹, fun t x => L.injective ?_⟩
    rw [apply_inv_apply, hg, smul_inv_smul]

lemma mem_rotationSubgroup {L : LinearFrameTransformation d} :
    L ∈ rotationSubgroup d ↔ ∃ g : EuclideanGroup.RotationGroup d, ∀ t x, L (t, x) = (t, g • x) :=
  Iff.rfl

/-- The rotations of space are the linear isometries of determinant one. -/
lemma mem_rotationSubgroup_iff {L : LinearFrameTransformation d} :
    L ∈ rotationSubgroup d ↔ ∃ R : Space d ≃ₗᵢ[ℝ] Space d,
      LinearMap.det R.toLinearMap = 1 ∧ L = ofIsometry R := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨EuclideanGroup.isometryOfOrthogonal g.val.linear, ?_, LinearEquiv.ext fun p => ?_⟩
    · rw [EuclideanGroup.det_isometryOfOrthogonal]
      exact g.property.1
    · rw [← Prod.mk.eta (p := p), hg]
      ext i
      · rfl
      · simp [EuclideanGroup.isometryOfOrthogonal_apply,
          show g.val.translation = 0 from g.property.2]
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨Q, rfl⟩ := EuclideanGroup.isometryOfOrthogonal_surjective R
    rw [EuclideanGroup.det_isometryOfOrthogonal] at hR
    refine ⟨⟨⟨0, Q⟩, hR, rfl⟩, fun t x => ?_⟩
    ext i
    · rfl
    · simp [EuclideanGroup.isometryOfOrthogonal_apply]

end LinearFrameTransformation
