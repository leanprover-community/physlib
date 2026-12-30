/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.ReferenceFrame.Coordinates
/-!

# A point particle on a path in space

The point particle that moves on a given path in space, in the coordinates of an inertial frame.

## i. Overview

The motion of a particle can be given by a path in space, a function from `Time` to `Space`. It can
also be given by a `ClassicalMechanics.ReferenceFrame.Particle`, which has a mass and a position in
the coordinates of a reference frame. This module takes a path to the particle that moves on it,
for any inertial frame.

The velocity of the particle in the frame is the velocity on the path minus that of the frame. The
acceleration does not depend on the motion of the frame. These are vectors in space. The inverse of
the map `Vector.dispIsometry` gives their coordinates in the frame.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.Particle.ofPath` : The particle that moves on a path.
- `ClassicalMechanics.ReferenceFrame.Particle.pointInSpace_ofPath` : Its position is on the path.
- `ClassicalMechanics.ReferenceFrame.Particle.velocity_ofPath` : Its velocity in the frame.
- `ClassicalMechanics.ReferenceFrame.Particle.acceleration_ofPath` : Its acceleration in the frame.

## iii. Table of contents

- A. The particle on a path

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics.ReferenceFrame

open Time

variable {d : ℕ} {frame : ReferenceFrame d} (h : frame.IsInertial) {x : Time → Space d}

/-!

## A. The particle on a path

-/

namespace Particle

/-- The point particle of mass `m` that moves on the path `x`, in the coordinates of an inertial
frame. -/
noncomputable def ofPath (m : ℝ+) (x : Time → Space d) (hx : Differentiable ℝ x)
    (hv : Differentiable ℝ (∂ₜᵥ x)) : frame.Particle where
  mass := m
  pos t := (Vector.dispIsometry t).symm
    (x (frame.timeEquiv t) -ᵥ frame.origin (frame.timeEquiv t))
  pos_twice_differentiable := by
    refine ⟨fun t => (h.hasDerivAt_dispIsometry_symm_vsub_origin hx t).differentiableAt, ?_⟩
    rw [funext fun t => (h.hasDerivAt_dispIsometry_symm_vsub_origin hx t).deriv]
    exact fun t => (h.hasDerivAt_dispIsometry_symm_derivVec_sub_velocity hv t).differentiableAt

variable (m : ℝ+) (hx : Differentiable ℝ x) (hv : Differentiable ℝ (∂ₜᵥ x))

@[simp]
lemma mass_ofPath : (ofPath h m x hx hv).mass = m := rfl

/-- The position in an inertial frame of the particle on a path is the displacement from the origin
of the frame to the point on the path. -/
lemma pos_ofPath (t : ℝ) : (ofPath h m x hx hv).pos t =
    (Vector.dispIsometry t).symm (x (frame.timeEquiv t) -ᵥ frame.origin (frame.timeEquiv t)) := rfl

/-- The point particle constructed from a path in space is on that path at all times. -/
@[simp]
lemma pointInSpace_ofPath (t : ℝ) :
    (ofPath h m x hx hv).pointInSpace t = x (frame.timeEquiv t) := by
  rw [Particle.pointInSpace_eq_dispIsometry, pos_ofPath, LinearIsometryEquiv.apply_symm_apply,
    vsub_vadd]

/-- The velocity in an inertial frame of the particle on a path is the velocity on the path minus
that of the frame. -/
@[simp]
lemma velocity_ofPath (t : ℝ) : (ofPath h m x hx hv).velocity t =
    (Vector.dispIsometry t).symm (∂ₜᵥ x (frame.timeEquiv t) - h.velocity) :=
  (h.hasDerivAt_dispIsometry_symm_vsub_origin hx t).deriv

/-- The acceleration in an inertial frame of the particle on a path is the acceleration on the
path. -/
@[simp]
lemma acceleration_ofPath (t : ℝ) : (ofPath h m x hx hv).acceleration t =
    (Vector.dispIsometry t).symm (∂ₜ (∂ₜᵥ x) (frame.timeEquiv t)) := by
  rw [acceleration, funext (velocity_ofPath h m hx hv)]
  exact (h.hasDerivAt_dispIsometry_symm_derivVec_sub_velocity hv t).deriv

end Particle

end ClassicalMechanics.ReferenceFrame
