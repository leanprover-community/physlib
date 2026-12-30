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
acceleration does not depend on the motion of the frame. The map `Vector.dispIsometry` takes a
vector in the coordinates of the frame to the vector in space.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.Particle.ofPath` : The particle that moves on a path.
- `ClassicalMechanics.ReferenceFrame.Particle.pointInSpace_ofPath` : Its position is on the path.
- `ClassicalMechanics.ReferenceFrame.Particle.velocity_ofPath` : Its velocity in the frame.
- `ClassicalMechanics.ReferenceFrame.Particle.acceleration_ofPath` : Its acceleration in the frame.

## iii. Table of contents

- A. Rates of change in the coordinates of an inertial frame
- B. The particle on a path

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics.ReferenceFrame

open Time

variable {d : ℕ} {frame : ReferenceFrame d} (h : frame.IsInertial) {x : Time → Space d}

/-!

## A. Rates of change in the coordinates of an inertial frame

-/

namespace IsInertial

/-- The displacement from the origin of an inertial frame to a moving point changes at the rate
given by the velocity of the point minus that of the frame. -/
lemma hasDerivAt_vsub_origin (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun t => x (frame.timeEquiv t) -ᵥ frame.origin (frame.timeEquiv t))
      (∂ₜᵥ x (frame.timeEquiv t) - h.velocity) t := by
  have h1 := frame.hasDerivAt_comp_timeEquiv
    ((Space.vsub_differentiable (frame.origin frame.timeOrigin)).comp hx) t
  have h2 : ∂ₜ ((fun p => p -ᵥ frame.origin frame.timeOrigin) ∘ x) (frame.timeEquiv t) =
      ∂ₜᵥ x (frame.timeEquiv t) := by
    rw [Time.deriv_eq, derivVec_eq_fderiv_vsub x (frame.origin frame.timeOrigin)]
    rfl
  rw [h2] at h1
  have h3 : HasDerivAt (fun t : ℝ => t • h.velocity) h.velocity t := by
    simpa using (hasDerivAt_id t).smul_const h.velocity
  refine (h1.sub h3).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have ho := h.origin_vsub_eq frame.timeOrigin (frame.timeEquiv s)
  rw [← timeEquiv_symm_apply, AffineEquiv.symm_apply_apply] at ho
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [← ho, vsub_sub_vsub_cancel_right]

/-- The coordinates of a moving point in an inertial frame change at the rate given by its velocity
relative to the frame. -/
lemma hasDerivAt_dispIsometry_symm_vsub_origin (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun t => (Vector.dispIsometry (frame := frame) t).symm
        (x (frame.timeEquiv t) -ᵥ frame.origin (frame.timeEquiv t)))
      ((Vector.dispIsometry t).symm (∂ₜᵥ x (frame.timeEquiv t) - h.velocity)) t := by
  simp only [h.dispIsometry_eq _ 0]
  exact (Vector.dispIsometry 0).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt_vsub_origin hx t)

/-- The velocity relative to an inertial frame changes at the rate given by the acceleration. -/
lemma hasDerivAt_dispIsometry_symm_velocity (hv : Differentiable ℝ (∂ₜᵥ x)) (t : ℝ) :
    HasDerivAt (fun t => (Vector.dispIsometry (frame := frame) t).symm
        (∂ₜᵥ x (frame.timeEquiv t) - h.velocity))
      ((Vector.dispIsometry t).symm (∂ₜ (∂ₜᵥ x) (frame.timeEquiv t))) t := by
  simp only [h.dispIsometry_eq _ 0]
  exact (Vector.dispIsometry 0).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    ((frame.hasDerivAt_comp_timeEquiv hv t).sub_const h.velocity)

end IsInertial

/-!

## B. The particle on a path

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
    exact fun t => (h.hasDerivAt_dispIsometry_symm_velocity hv t).differentiableAt

variable (m : ℝ+) (hx : Differentiable ℝ x) (hv : Differentiable ℝ (∂ₜᵥ x))

@[simp]
lemma mass_ofPath : (ofPath h m x hx hv).mass = m := rfl

/-- The particle moves on the given path. -/
@[simp]
lemma pointInSpace_ofPath (t : ℝ) :
    (ofPath h m x hx hv).pointInSpace t = x (frame.timeEquiv t) := by
  have h1 := (Vector.dispIsometry (frame := frame) t).apply_symm_apply
    (x (frame.timeEquiv t) -ᵥ frame.origin (frame.timeEquiv t))
  exact (congrArg (· +ᵥ frame.origin (frame.timeEquiv t)) h1).trans (vsub_vadd _ _)

/-- The velocity of the particle in an inertial frame is the velocity on the path minus that of the
frame. -/
@[simp]
lemma velocity_ofPath (t : ℝ) : (ofPath h m x hx hv).velocity t =
    (Vector.dispIsometry t).symm (∂ₜᵥ x (frame.timeEquiv t) - h.velocity) :=
  (h.hasDerivAt_dispIsometry_symm_vsub_origin hx t).deriv

/-- The acceleration of the particle in an inertial frame is that on the path. -/
@[simp]
lemma acceleration_ofPath (t : ℝ) : (ofPath h m x hx hv).acceleration t =
    (Vector.dispIsometry t).symm (∂ₜ (∂ₜᵥ x) (frame.timeEquiv t)) := by
  rw [acceleration, funext (velocity_ofPath h m hx hv)]
  exact (h.hasDerivAt_dispIsometry_symm_velocity hv t).deriv

end Particle

end ClassicalMechanics.ReferenceFrame
