/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.KinematicalGroup.Basic
public import PhyslibAlpha.SpaceAndTime.ReferenceFrame.Galilean

/-!

# The kinematical group of Physlib's inertial frames

The transformations between inertial orthonormal reference frames with a common origin of time and
space and axes of the same handedness are the elements of `KinematicalGroup.galilean`.

## i. Overview

A `KinematicalGroup` describes inertial frames only through the transformations between them.
`ClassicalMechanics.ReferenceFrame` describes the frames themselves, and
`ClassicalMechanics.ReferenceFrame.IsInertial` selects the inertial ones. All these frames share one
absolute time. This module shows that the transformations between the inertial orthonormal frames
with a common origin of time and space and axes of the same handedness form the Galilean example of
a kinematical group.

Lorentz boosts mix time and space, and do not relate two frames of this kind.

These conditions on the frames are needed because a kinematical group consists of linear
transformations, and contains no changes of units and no reflections.

## ii. Key results

- `KinematicalGroup.mem_galilean_iff_exists_coordChange` : The elements of
  `KinematicalGroup.galilean` are the changes of coordinates from a given inertial orthonormal frame
  to those with a common origin and axes of the same handedness.
- `KinematicalGroup.coe_galilean_eq_setOf_coordChange` : They are the changes of coordinates between
  any two inertial orthonormal frames with a common origin and axes of the same handedness.

## iii. Table of contents

- A. The changes of coordinates between inertial frames

## iv. References

* None.

-/

@[expose] public section

open LinearFrameTransformation ClassicalMechanics

namespace KinematicalGroup

variable {d : ℕ}

/-!

## A. The changes of coordinates between inertial frames

-/

/-- For every inertial orthonormal frame `F`, the elements of the Galilean kinematical group are the
changes of coordinates from `F` to the inertial orthonormal frames which have a common origin of
time and space with `F` and axes of the same handedness. -/
lemma mem_galilean_iff_exists_coordChange {F : ReferenceFrame d} (h : F.IsInertial)
    (ho : F.Orthonormal) {L : LinearFrameTransformation d} :
    L ∈ (KinematicalGroup.galilean d).toSubgroup ↔ ∃ F' : ReferenceFrame d,
      F'.IsInertial ∧ F'.Orthonormal ∧ F.HasCommonOrigin F' ∧ F.SameHandedness F' ∧
        ∀ p, L p = F.coordChange F' p := by
  constructor
  · rintro ⟨g, h1, h2, h3, h4⟩
    obtain ⟨F', h', ho', rfl⟩ := ReferenceFrame.exists_galileanChange_eq h ho g
    exact ⟨F', h', ho', (ReferenceFrame.hasCommonOrigin_iff h ho h' ho').2 ⟨h1, h2⟩,
      (ReferenceFrame.det_galileanChange_eq_one_iff h ho h' ho').1 h3, fun p => by
        rw [h4, ReferenceFrame.coordChange_eq_galileanChange_smul h ho h' ho']⟩
  · rintro ⟨F', h', ho', hc, hs, hL⟩
    obtain ⟨h1, h2⟩ := (ReferenceFrame.hasCommonOrigin_iff h ho h' ho').1 hc
    exact ⟨ReferenceFrame.galileanChange h ho h' ho', h1, h2,
      (ReferenceFrame.det_galileanChange_eq_one_iff h ho h' ho').2 hs, fun p => by
        rw [hL, ReferenceFrame.coordChange_eq_galileanChange_smul h ho h' ho']⟩

/-- The elements of the Galilean kinematical group are exactly the transformations between inertial
orthonormal frames with a common origin of time and space and axes of the same handedness. -/
lemma coe_galilean_eq_setOf_coordChange (d : ℕ) :
    ((KinematicalGroup.galilean d).toSubgroup : Set (LinearFrameTransformation d)) =
      {L | ∃ F F' : ReferenceFrame d, (F.IsInertial ∧ F.Orthonormal) ∧
        (F'.IsInertial ∧ F'.Orthonormal) ∧ F.HasCommonOrigin F' ∧ F.SameHandedness F' ∧
          ∀ p, L p = F.coordChange F' p} := by
  ext L
  constructor
  · intro hL
    obtain ⟨F', h', ho', hL'⟩ := (mem_galilean_iff_exists_coordChange
      ReferenceFrame.standard_isInertial ReferenceFrame.standard_orthonormal).1 hL
    exact ⟨_, F', ⟨ReferenceFrame.standard_isInertial, ReferenceFrame.standard_orthonormal⟩,
      ⟨h', ho'⟩, hL'⟩
  · rintro ⟨F, F', ⟨h, ho⟩, ⟨h', ho'⟩, hL⟩
    exact (mem_galilean_iff_exists_coordChange h ho).2 ⟨F', h', ho', hL⟩

end KinematicalGroup
