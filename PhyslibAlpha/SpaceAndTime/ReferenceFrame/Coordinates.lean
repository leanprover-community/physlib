/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Physlib.ClassicalMechanics.PointParticle.Basic
public import Physlib.SpaceAndTime.ReferenceFrame
public import Physlib.SpaceAndTime.Space.Module
public import Physlib.SpaceAndTime.TimeAndSpace.Basic
public import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!

# The coordinates of events in a reference frame

A reference frame assigns coordinates of time and space to every event, and two reference frames
are related by a change of these coordinates.

## i. Overview

An event is an instant of time together with a point of space. A `ReferenceFrame` has a time origin
and carries a spatial origin and a basis through time. It therefore assigns to an event the time
elapsed since its time origin, and the components of the displacement from its spatial origin at
that instant. The frame need not be inertial or orthonormal here.

Events and their coordinates are both described by `TimeAndSpace d`. The standard frame, which is
at rest with the standard basis, assigns to every event its own time and position as coordinates.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.eventCoord` : The coordinates of events in a frame.
- `ClassicalMechanics.ReferenceFrame.hasDerivAt_comp_timeEquiv` : The derivative with respect to the
  time coordinate of a frame is the time derivative.
- `ClassicalMechanics.ReferenceFrame.eventCoord_pointInSpace` : The coordinates of a particle are
  the components of its position in the frame.
- `ClassicalMechanics.ReferenceFrame.IsInertial.hasDerivAt_dispIsometry_symm_vsub_origin` : The
  coordinates of a moving point change at the rate given by its velocity relative to the frame.
- `ClassicalMechanics.ReferenceFrame.coordChange` : The change of coordinates between two frames.
- `ClassicalMechanics.ReferenceFrame.HasCommonOrigin` : Two frames have a common origin of time and
  space.
- `ClassicalMechanics.ReferenceFrame.SameHandedness` : The axes of two frames have the same
  handedness.
- `ClassicalMechanics.ReferenceFrame.standard` : The standard frame.

## iii. Table of contents

- A. The coordinates of an event
- B. Vectors and particles
- C. Moving points in an inertial frame
- D. The change of coordinates between two frames
- E. Common origin and handedness
- F. The standard frame

## iv. References

* None.

-/

@[expose] public noncomputable section

open scoped Manifold

namespace ClassicalMechanics.ReferenceFrame

variable {d : ℕ} (F F' F'' : ReferenceFrame d)

/-!

## A. The coordinates of an event

-/

lemma timeEquiv_symm_apply (t : Time) : F.timeEquiv.symm t = t -ᵥ F.timeOrigin := rfl

open Time in
/-- The derivative with respect to the time coordinate of a frame is the time derivative. -/
lemma hasDerivAt_comp_timeEquiv {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {w : Time → M}
    {t : ℝ} (hw : DifferentiableAt ℝ w (F.timeEquiv t)) :
    HasDerivAt (fun t => w (F.timeEquiv t)) (∂ₜ w (F.timeEquiv t)) t := by
  have ht (s : ℝ) : F.timeEquiv s = toRealCLE.symm (s + F.timeOrigin.val) := by
    ext
    simp only [timeEquiv, map_add]
    rfl
  simp only [ht] at hw ⊢
  exact HasDerivAt.comp_add_const t F.timeOrigin.val (hasDerivAt_comp_toRealCLE_symm w _ hw)

/-- The coordinates which a frame assigns to an event. The first one is the time elapsed since the
time origin of the frame. The others are the components of the displacement from the spatial origin
of the frame at the instant of the event. -/
def eventCoord : TimeAndSpace d ≃ TimeAndSpace d where
  toFun e := (⟨F.timeEquiv.symm e.1⟩, ⟨(F.basis e.1).equivFun (e.2 -ᵥ F.origin e.1)⟩)
  invFun p := (F.timeEquiv p.1.val,
    (F.basis (F.timeEquiv p.1.val)).equivFun.symm p.2.val +ᵥ F.origin (F.timeEquiv p.1.val))
  left_inv e := by simp
  right_inv p := by
    ext i
    · simp
    · simp only [vadd_vsub, LinearEquiv.apply_symm_apply]

lemma eventCoord_apply (e : TimeAndSpace d) : F.eventCoord e =
    (⟨F.timeEquiv.symm e.1⟩, ⟨(F.basis e.1).equivFun (e.2 -ᵥ F.origin e.1)⟩) := rfl

/-!

## B. Vectors and particles

-/

/-- The components of a displacement from the spatial origin of the frame, taken as position
coordinates, give the point displaced from the origin by it. -/
lemma eventCoord_symm_components (t : ℝ) (v : F.Vector) :
    F.eventCoord.symm (⟨t⟩, ⟨v.components⟩) =
      (F.timeEquiv t, Vector.dispEquiv t v +ᵥ F.origin (F.timeEquiv t)) := rfl

/-- The coordinates of the event at which a particle is at the time coordinate `t` are `t` and the
components of the position of the particle in the frame. -/
lemma eventCoord_pointInSpace (particle : F.Particle) (t : ℝ) :
    F.eventCoord (F.timeEquiv t, particle.pointInSpace t) =
      (⟨t⟩, ⟨(particle.pos t).components⟩) := by
  rw [← Equiv.eq_symm_apply, eventCoord_symm_components, Particle.pointInSpace]

/-- The point in space at which a particle is, in terms of its position in the frame. -/
lemma Particle.pointInSpace_eq_dispIsometry (particle : F.Particle) (t : ℝ) :
    particle.pointInSpace t = Vector.dispIsometry t (particle.pos t) +ᵥ F.origin (F.timeEquiv t) :=
  rfl

variable {F} in
/-- In an inertial frame the components of a vector stand for the same vector at all times. -/
lemma IsInertial.dispIsometry_eq (h : F.IsInertial) (t t' : ℝ) :
    Vector.dispIsometry (frame := F) t = Vector.dispIsometry t' :=
  LinearIsometryEquiv.toLinearEquiv_injective <|
    congrArg (fun b : Module.Basis _ ℝ _ => Vector.componentLinearEquiv.trans b.equivFun.symm)
      (h.basis_constant (F.timeEquiv t) (F.timeEquiv t'))

/-!

## C. Moving points in an inertial frame

-/

section

open Time

variable {F}

/-- The displacement from the origin of an inertial frame to a moving point changes at the rate
given by the velocity of the point minus that of the frame. -/
lemma IsInertial.hasDerivAt_vsub_origin (h : F.IsInertial) {x : Time → Space d}
    (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun t => x (F.timeEquiv t) -ᵥ F.origin (F.timeEquiv t))
      (∂ₜᵥ x (F.timeEquiv t) - h.velocity) t := by
  have h1 := F.hasDerivAt_comp_timeEquiv (t := t)
    ((Space.vsub_differentiable (F.origin F.timeOrigin)).comp hx _)
  rw [Function.comp_def, Time.deriv_vsub_const] at h1
  have h3 : HasDerivAt (fun t : ℝ => t • h.velocity) h.velocity t := by
    simpa using (hasDerivAt_id t).smul_const h.velocity
  refine (h1.sub h3).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have ho := h.origin_vsub_eq F.timeOrigin (F.timeEquiv s)
  rw [← timeEquiv_symm_apply, AffineEquiv.symm_apply_apply] at ho
  simp only [Pi.sub_apply]
  rw [← ho, vsub_sub_vsub_cancel_right]

/-- The coordinates of a moving point in an inertial frame change at the rate given by its velocity
relative to the frame. -/
lemma IsInertial.hasDerivAt_dispIsometry_symm_vsub_origin (h : F.IsInertial) {x : Time → Space d}
    (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun t => (Vector.dispIsometry (frame := F) t).symm
        (x (F.timeEquiv t) -ᵥ F.origin (F.timeEquiv t)))
      ((Vector.dispIsometry t).symm (∂ₜᵥ x (F.timeEquiv t) - h.velocity)) t := by
  simp only [h.dispIsometry_eq _ 0]
  exact (Vector.dispIsometry 0).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt_vsub_origin hx t)

/-- The velocity of a moving point relative to an inertial frame changes at the rate given by the
acceleration of the point. -/
lemma IsInertial.hasDerivAt_dispIsometry_symm_derivVec_sub_velocity (h : F.IsInertial)
    {x : Time → Space d} (hv : Differentiable ℝ (∂ₜᵥ x)) (t : ℝ) :
    HasDerivAt (fun t => (Vector.dispIsometry (frame := F) t).symm
        (∂ₜᵥ x (F.timeEquiv t) - h.velocity))
      ((Vector.dispIsometry t).symm (∂ₜ (∂ₜᵥ x) (F.timeEquiv t))) t := by
  simp only [h.dispIsometry_eq _ 0]
  exact (Vector.dispIsometry 0).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    ((F.hasDerivAt_comp_timeEquiv (hv _)).sub_const h.velocity)

end

/-!

## D. The change of coordinates between two frames

-/

/-- The change of coordinates from the frame `F` to the frame `F'`. It maps the coordinates of an
event in `F` to the coordinates of the same event in `F'`. -/
def coordChange : TimeAndSpace d ≃ TimeAndSpace d :=
  F.eventCoord.symm.trans F'.eventCoord

@[simp]
lemma coordChange_eventCoord (e : TimeAndSpace d) :
    F.coordChange F' (F.eventCoord e) = F'.eventCoord e := by
  simp [coordChange]

@[simp]
lemma coordChange_self : F.coordChange F = Equiv.refl _ :=
  F.eventCoord.symm_trans_self

lemma coordChange_symm : (F.coordChange F').symm = F'.coordChange F := rfl

lemma coordChange_trans :
    (F.coordChange F').trans (F'.coordChange F'') = F.coordChange F'' := by
  ext1 p
  simp [coordChange]

/-!

## E. Common origin and handedness

-/

/-- Two frames have a common origin of time and space if their time origins agree, and their spatial
origins agree at this instant. -/
structure HasCommonOrigin : Prop where
  /-- The time origins agree. -/
  timeOrigin_eq : F.timeOrigin = F'.timeOrigin
  /-- The spatial origins agree at the time origin. -/
  origin_eq : F.origin F.timeOrigin = F'.origin F'.timeOrigin

/-- The axes of two frames have the same handedness if they have the same orientation at every
time. -/
def SameHandedness : Prop :=
  ∀ t, (F.basis t).orientation = (F'.basis t).orientation

/-!

## F. The standard frame

-/

/-- The frame at rest at the origin of space, with time origin zero and the standard basis as
axes. -/
def standard (d : ℕ) : ReferenceFrame d where
  timeOrigin := 0
  origin _ := 0
  origin_smooth := contMDiff_const
  basis _ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  basis_smooth _ := contMDiff_const
  gram_matrix_constant _ _ := rfl

lemma standard_orthonormal : (standard d).Orthonormal := fun _ => by
  simp [standard]

lemma standard_isInertial : (standard d).IsInertial where
  velocity_constant _ _ := by
    simp only [velocity, standard, mfderiv_const]
    rfl
  basis_constant _ _ := rfl

/-- In the standard frame, the coordinates of an event are its time and its position. -/
lemma standard_eventCoord : (standard d).eventCoord = Equiv.refl _ := by
  ext e i
  · simp [eventCoord_apply, standard, timeEquiv]
  · simp [eventCoord_apply, standard]

end ClassicalMechanics.ReferenceFrame
