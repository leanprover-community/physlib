/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Physlib.SpaceAndTime.SpaceTime.Basic

/-!

# Inertial frames of special relativity

An inertial frame of special relativity assigns coordinates of time and space to every event of
spacetime, and has its own notion of simultaneity.

## i. Overview

The speed of light is the same for all observers who move without acceleration. They therefore
cannot share one time, and each of them uses an inertial frame with a time of its own. An inertial
frame is given by an event, which is its origin, and by a time axis and `d` space axes. Clocks at
rest in the frame move through spacetime along the time axis. The axes are orthonormal for the
Minkowski product. For this reason the interval between two events is given by the same formula in
the coordinates of every inertial frame.

The signature of the Minkowski product is `(+, -, …, -)`. The frames of
`ClassicalMechanics.ReferenceFrame`, in contrast, share one absolute time.

The time coordinate is a length, as in `SpaceTime`. The speed of light converts it to a time through
`SpaceTime.toTimeAndSpace`. No restriction is made on the direction of time or on the handedness
of the axes.

Two events are simultaneous in a frame if their time coordinates agree. Two frames agree on which
events are simultaneous only if their time axes are equal or opposite. There is therefore no time
common to all inertial frames.

## ii. Key results

- `SpaceTime.InertialFrame` : An inertial frame of special relativity.
- `SpaceTime.InertialFrame.eventCoord` : The coordinates of events in a frame.
- `SpaceTime.InertialFrame.coordChange` : The change of coordinates between two frames.
- `SpaceTime.InertialFrame.SameTimeOrientation` : The time axes of two frames have the same
  direction of time. This is a reflexive and symmetric relation.
- `SpaceTime.InertialFrame.SameSpaceTimeOrientation` : The axes of two frames have the same
  orientation in spacetime.
- `SpaceTime.InertialFrame.forall_simultaneous_iff` : The relativity of simultaneity.

## iii. Table of contents

- A. Inertial frames
- B. Components of vectors
- C. The coordinates of an event
- D. The change of coordinates between two frames
- E. Orientation of time and of spacetime
- F. The standard frame
- G. The relativity of simultaneity

## iv. References

* S. M. Carroll, Lecture Notes on General Relativity (1997), Ch. 1, p. 3, for inertial frames
  and the relativity of simultaneity. The metric there has the opposite sign.
  <https://arxiv.org/pdf/gr-qc/9712019#page=10>
  [ref: Carroll1997]

-/

@[expose] public noncomputable section

open Lorentz Lorentz.Vector

namespace SpaceTime

/-!

## A. Inertial frames

-/

/-- An inertial frame of special relativity, given by an origin in spacetime and by axes which are
orthonormal for the Minkowski product. The axis `Sum.inl 0` is the time axis and the axes
`Sum.inr i` are the space axes. -/
@[ext]
structure InertialFrame (d : ℕ := 3) where
  /-- The event with all coordinates zero. -/
  origin : SpaceTime d
  /-- The time axis and the space axes. -/
  basis : Module.Basis (Fin 1 ⊕ Fin d) ℝ (Vector d)
  /-- The axes are orthonormal for the Minkowski product. -/
  minkowskiProduct_basis : ∀ μ ν, ⟪basis μ, basis ν⟫ₘ = minkowskiMatrix μ ν

namespace InertialFrame

variable {d : ℕ} (F F' F'' : InertialFrame d)

/-!

## B. Components of vectors

-/

/-- The components of a vector of spacetime along the axes of an inertial frame. -/
def components : Vector d ≃ₗ[ℝ] Vector d := F.basis.equiv Vector.basis (Equiv.refl _)

@[simp]
lemma components_basis (μ : Fin 1 ⊕ Fin d) : F.components (F.basis μ) = Vector.basis μ := by
  simp [components]

@[simp]
lemma components_symm_basis (μ : Fin 1 ⊕ Fin d) :
    F.components.symm (Vector.basis μ) = F.basis μ := by
  rw [LinearEquiv.symm_apply_eq, components_basis]

lemma components_apply_eq_repr (v : Vector d) (μ : Fin 1 ⊕ Fin d) :
    F.components v μ = F.basis.repr v μ := by
  rw [← basis_repr_apply, components, Module.Basis.equiv]
  simp

/-- The Minkowski product of two vectors is given by the same formula in the components of every
inertial frame. -/
@[simp]
lemma minkowskiProduct_components (v w : Vector d) :
    ⟪F.components v, F.components w⟫ₘ = ⟪v, w⟫ₘ := by
  have h : IsLorentz (F.components.symm : Vector d →ₗ[ℝ] Vector d) := by
    refine (isLorentz_iff_basis _).2 fun μ ν => ?_
    rw [minkowskiProduct_basis_basis, LinearEquiv.coe_toLinearMap, components_symm_basis,
      components_symm_basis, F.minkowskiProduct_basis]
  simpa using (h (F.components v) (F.components w)).symm

@[simp]
lemma minkowskiProduct_components_symm (v w : Vector d) :
    ⟪F.components.symm v, F.components.symm w⟫ₘ = ⟪v, w⟫ₘ := by
  rw [← F.minkowskiProduct_components, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The component of a vector along an axis of an inertial frame is its Minkowski product with this
axis, with a minus sign for the space axes. -/
lemma components_apply (v : Vector d) (μ : Fin 1 ⊕ Fin d) :
    F.components v μ = minkowskiMatrix μ μ * ⟪F.basis μ, v⟫ₘ := by
  rw [← F.minkowskiProduct_components, components_basis, minkowskiProduct_basis_left, ← mul_assoc,
    ← sq, minkowskiMatrix.η_apply_sq_eq_one, one_mul]

/-- A vector which is orthogonal to all space axes of an inertial frame is a multiple of its time
axis. -/
lemma eq_smul_basis_inl_0_of_forall_minkowskiProduct_eq_zero {v : Vector d}
    (h : ∀ i, ⟪F.basis (Sum.inr i), v⟫ₘ = 0) :
    v = F.components v (Sum.inl 0) • F.basis (Sum.inl 0) := by
  refine F.components.injective ?_
  ext μ
  rw [map_smul, components_basis, apply_smul]
  match μ with
  | Sum.inl 0 => simp
  | Sum.inr i => simp [components_apply, h i]

/-!

## C. The coordinates of an event

-/

/-- The coordinates which an inertial frame assigns to an event. They are the components of the
displacement from the origin of the frame. The type `SpaceTime d` is used both for the events and
for their coordinates, so that the Poincaré group acts on the coordinates. -/
def eventCoord : SpaceTime d ≃ SpaceTime d where
  toFun x := F.components (x - F.origin)
  invFun y := F.components.symm y + F.origin
  left_inv x := by simp
  right_inv y := by simp

lemma eventCoord_apply (x : SpaceTime d) : F.eventCoord x = F.components (x - F.origin) := rfl

lemma eventCoord_symm_apply (y : SpaceTime d) :
    F.eventCoord.symm y = F.components.symm y + F.origin := rfl

@[simp]
lemma eventCoord_origin : F.eventCoord F.origin = 0 := by
  simp [eventCoord_apply]

lemma eventCoord_sub_eventCoord (x y : SpaceTime d) :
    F.eventCoord x - F.eventCoord y = F.components (x - y) := by
  rw [eventCoord_apply, eventCoord_apply, ← map_sub, sub_sub_sub_cancel_right]

/-- An inertial frame is determined by the coordinates which it assigns to events. -/
lemma eventCoord_injective : Function.Injective (eventCoord (d := d)) := by
  intro F F' h
  have h0 : F.origin = F'.origin := by
    rw [← F'.eventCoord.injective.eq_iff, ← h, eventCoord_origin, h, eventCoord_origin]
  refine InertialFrame.ext h0 (Module.Basis.eq_of_apply_eq fun μ => ?_)
  have h1 := congrArg (fun e : SpaceTime d ≃ SpaceTime d => e.symm (Vector.basis μ)) h
  simpa [eventCoord_symm_apply, h0] using h1

/-!

## D. The change of coordinates between two frames

-/

/-- The change of coordinates from the inertial frame `F` to the inertial frame `F'`. It maps the
coordinates of an event in `F` to the coordinates of the same event in `F'`. -/
def coordChange : SpaceTime d ≃ SpaceTime d :=
  F.eventCoord.symm.trans F'.eventCoord

@[simp]
lemma coordChange_eventCoord (x : SpaceTime d) :
    F.coordChange F' (F.eventCoord x) = F'.eventCoord x := by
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

## E. Orientation of time and of spacetime

-/

/-- Two inertial frames have the same orientation of time if the clocks at rest in one of them run
forward in time in the other one. -/
def SameTimeOrientation : Prop := 0 < ⟪F.basis (Sum.inl 0), F'.basis (Sum.inl 0)⟫ₘ

lemma SameTimeOrientation.refl : F.SameTimeOrientation F := by
  simp [SameTimeOrientation, F.minkowskiProduct_basis]

variable {F F'} in
lemma SameTimeOrientation.symm (h : F.SameTimeOrientation F') : F'.SameTimeOrientation F := by
  rwa [SameTimeOrientation, minkowskiProduct_symm]

/-- The axes of two inertial frames have the same orientation in spacetime. For frames with the
same orientation of time, this means that their space axes have the same handedness. -/
def SameSpaceTimeOrientation : Prop := F.basis.orientation = F'.basis.orientation

/-!

## F. The standard frame

-/

/-- The inertial frame with the zero of spacetime as origin and the standard basis as axes. -/
def standard (d : ℕ) : InertialFrame d where
  origin := 0
  basis := Vector.basis
  minkowskiProduct_basis := minkowskiProduct_basis_basis

/-- In the standard inertial frame, the coordinates of an event are its components in spacetime. -/
lemma standard_eventCoord : (standard d).eventCoord = Equiv.refl _ := by
  ext1 x
  simp [eventCoord_apply, components, standard]

/-!

## G. The relativity of simultaneity

-/

/-- Two events are simultaneous in an inertial frame if their time coordinates in this frame
agree. -/
def Simultaneous (x y : SpaceTime d) : Prop :=
  F.eventCoord x (Sum.inl 0) = F.eventCoord y (Sum.inl 0)

/-- Two events are simultaneous in an inertial frame exactly if their displacement is orthogonal to
the time axis of the frame. -/
lemma simultaneous_iff (x y : SpaceTime d) :
    F.Simultaneous x y ↔ ⟪F.basis (Sum.inl 0), x - y⟫ₘ = 0 := by
  have h := F.components_apply (x - y) (Sum.inl 0)
  rw [minkowskiMatrix.inl_0_inl_0, one_mul, ← eventCoord_sub_eventCoord, apply_sub] at h
  rw [Simultaneous, ← h, sub_eq_zero]

/-- Two inertial frames agree on which events are simultaneous exactly if their time axes are equal
or opposite. -/
lemma forall_simultaneous_iff :
    (∀ x y, F.Simultaneous x y ↔ F'.Simultaneous x y) ↔
      F'.basis (Sum.inl 0) = F.basis (Sum.inl 0) ∨
        F'.basis (Sum.inl 0) = -F.basis (Sum.inl 0) := by
  simp only [simultaneous_iff]
  constructor
  · intro h
    obtain ⟨a, h1⟩ : ∃ a : ℝ, F'.basis (Sum.inl 0) = a • F.basis (Sum.inl 0) := by
      refine ⟨_, F.eq_smul_basis_inl_0_of_forall_minkowskiProduct_eq_zero fun i => ?_⟩
      have h2 := (h (F.basis (Sum.inr i)) 0).1 (by simp [F.minkowskiProduct_basis])
      rwa [sub_zero, minkowskiProduct_symm] at h2
    have h3 := F'.minkowskiProduct_basis (Sum.inl 0) (Sum.inl 0)
    rw [h1, minkowskiProduct_smul_self, F.minkowskiProduct_basis, minkowskiMatrix.inl_0_inl_0,
      mul_one, sq, mul_self_eq_one_iff] at h3
    rcases h3 with h3 | h3 <;> simp [h1, h3]
  · rintro (h | h) x y
    · rw [h]
    · rw [h, map_neg, _root_.neg_apply, neg_eq_zero]

end InertialFrame

end SpaceTime
