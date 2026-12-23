/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.ReferenceFrame
public import Physlib.SpaceAndTime.Space.Origin
public import Physlib.SpaceAndTime.Time.InnerProductSpace
/-!

# The laboratory frame

The reference frame at rest at the origin of space, with the standard axes.

## i. Overview

Fields such as the electric and magnetic fields are functions on `Time` and `Space`. The motion of a
particle in such fields is a path in `Space`, whereas `ClassicalMechanics.ReferenceFrame.Particle`
describes a motion by its coordinates in a reference frame. The laboratory frame connects the two
descriptions. Its origin is at rest, its axes are the standard axes of space, and its time
coordinate is that of `Time`. It is inertial and orthonormal.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.laboratory` : The laboratory frame.
- `ClassicalMechanics.ReferenceFrame.laboratory_isInertial` : It is inertial.
- `ClassicalMechanics.ReferenceFrame.laboratory_orthonormal` : It is orthonormal.
- `ClassicalMechanics.ReferenceFrame.toLaboratory` : The isometry from vectors of space to vectors
  of the laboratory frame.

## iii. Table of contents

- A. The laboratory frame
- B. Vectors in the laboratory frame

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics.ReferenceFrame

variable {d : ℕ}

/-!

## A. The laboratory frame

-/

/-- The reference frame at rest at the origin of space, with the standard axes. -/
noncomputable def laboratory (d : ℕ) : ReferenceFrame d where
  timeOrigin := 0
  origin _ := 0
  origin_smooth := contMDiff_const
  basis _ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  basis_smooth _ := contMDiff_const
  gram_matrix_constant _ _ := rfl

/-- The laboratory frame is inertial. -/
lemma laboratory_isInertial : (laboratory d).IsInertial where
  velocity_constant _ _ := by
    simp only [ReferenceFrame.velocity, laboratory, mfderiv_const]
    rfl
  basis_constant _ _ := rfl

/-- The axes of the laboratory frame are orthonormal. -/
lemma laboratory_orthonormal : (laboratory d).Orthonormal := fun _ => by
  simp [laboratory]

/-- The time coordinate of the laboratory frame is that of `Time`. -/
@[simp]
lemma laboratory_timeEquiv (t : ℝ) : (laboratory d).timeEquiv t = ⟨t⟩ := by
  ext
  simp [timeEquiv, laboratory]

/-!

## B. Vectors in the laboratory frame

-/

/-- The isometry that takes a vector of space to the vector of the laboratory frame with the same
components. -/
noncomputable def toLaboratory :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] (laboratory d).Vector :=
  (Vector.dispIsometry 0).symm

/-- The displacement in space that a vector of the laboratory frame represents does not depend on
time. -/
@[simp]
lemma dispEquiv_toLaboratory (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Vector.dispEquiv t (toLaboratory v) = v :=
  (Vector.dispIsometry (frame := laboratory d) 0).apply_symm_apply v

/-- A vector in the laboratory frame has the same components as the vector of space. -/
@[simp]
lemma toLaboratory_components (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (toLaboratory v).components i = v i := by
  have h : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun.symm
      (toLaboratory v).components = v := dispEquiv_toLaboratory 0 v
  rw [LinearEquiv.symm_apply_eq] at h
  simp [h]

end ClassicalMechanics.ReferenceFrame
