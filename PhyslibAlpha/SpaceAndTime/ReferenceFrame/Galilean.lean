/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Physlib.SpaceAndTime.GalileanGroup.Basic
public import Physlib.SpaceAndTime.Space.EuclideanGroup.AffineGroup
public import PhyslibAlpha.SpaceAndTime.ReferenceFrame.Coordinates
public import PhyslibAlpha.SpaceAndTime.Space.ContMDiff
import PhyslibAlpha.SpaceAndTime.GalileanGroup.Faithful

/-!

# Inertial frames and the Galilean group

The changes of coordinates between inertial orthonormal reference frames are the transformations of
the Galilean group.

## i. Overview

Two inertial orthonormal frames differ by a rotation or reflection of their axes, by a relative
velocity, and by the choice of their origins of time and space. These data form an element of
`GalileanGroup d`. This module shows that this element acts on time and space as the change of
coordinates between the two frames. Conversely, every element of the Galilean group is the change of
coordinates from a given inertial orthonormal frame to some inertial orthonormal frame.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.galileanChange` : The element of the Galilean group which
  relates two inertial orthonormal frames.
- `ClassicalMechanics.ReferenceFrame.coordChange_eq_galileanChange_smul` : It acts as the change of
  coordinates.
- `ClassicalMechanics.ReferenceFrame.galileanChange_mul_galileanChange` : Successive changes of
  frame multiply.
- `ClassicalMechanics.ReferenceFrame.Orthonormal.transform` : The frame obtained from an inertial
  orthonormal frame by a Galilean transformation.
- `ClassicalMechanics.ReferenceFrame.exists_coordChange_eq_smul` : Every element of the Galilean
  group is the change of coordinates to some inertial orthonormal frame.
- `ClassicalMechanics.ReferenceFrame.det_galileanChange_eq_one_iff` : The Galilean transformation
  between two frames contains no reflection exactly if their axes have the same handedness.

## iii. Table of contents

- A. The axes of an inertial orthonormal frame
- B. The Galilean transformation between two frames
- C. Identity, inverse and composition
- D. Common origin and handedness
- E. Every Galilean transformation is a change of coordinates

## iv. References

* None.

-/

@[expose] public noncomputable section

open EuclideanGroup
open scoped Manifold ContDiff

namespace ClassicalMechanics.ReferenceFrame

variable {d : ℕ} {F F' F'' : ReferenceFrame d}

/-!

## A. The axes of an inertial orthonormal frame

-/

/-- The axes of an orthonormal frame at the time `t` as an orthonormal basis. -/
def Orthonormal.axes (ho : F.Orthonormal) (t : Time) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (F.basis t).toOrthonormalBasis (ho t)

@[simp]
lemma Orthonormal.axes_toBasis (ho : F.Orthonormal) (t : Time) :
    (ho.axes t).toBasis = F.basis t :=
  (F.basis t).toBasis_toOrthonormalBasis (ho t)

lemma IsInertial.axes_eq (h : F.IsInertial) (ho : F.Orthonormal) (t s : Time) :
    ho.axes t = ho.axes s := by
  refine DFunLike.coe_injective ?_
  rw [← OrthonormalBasis.coe_toBasis, ← OrthonormalBasis.coe_toBasis, ho.axes_toBasis,
    ho.axes_toBasis, h.basis_constant t s]

/-- The coordinates of an event in an orthonormal frame, in terms of its axes. -/
lemma Orthonormal.eventCoord_eq (ho : F.Orthonormal) (e : TimeAndSpace d) : F.eventCoord e =
    (⟨F.timeEquiv.symm e.1⟩, Space.basis.repr.symm ((ho.axes e.1).repr (e.2 -ᵥ F.origin e.1))) := by
  rw [eventCoord_apply]
  refine Prod.ext rfl ?_
  ext i
  simp [Orthonormal.axes]

/-!

## B. The Galilean transformation between two frames

-/

/-- The Galilean transformation from the coordinates in an inertial orthonormal frame `F` to those
in an inertial orthonormal frame `F'`. It consists of the rotation or reflection which turns the
components of a vector in `F` into those in `F'`, of the velocity of `F` relative to `F'`, given by
its components along the axes of `F'`, and of the coordinates in `F'` of the time origin of `F` and
of its spatial origin at that time. -/
def galileanChange (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : GalileanGroup d where
  rotation := linearIsometryEquivToOrthogonal
    ((ho.axes F.timeOrigin).repr.symm.trans (ho'.axes F.timeOrigin).repr)
  velocity := (ho'.axes F.timeOrigin).repr (h.velocity - h'.velocity)
  spaceTranslation :=
    (ho'.axes F.timeOrigin).repr (F.origin F.timeOrigin -ᵥ F'.origin F.timeOrigin)
  timeTranslation := ⟨F.timeOrigin -ᵥ F'.timeOrigin⟩

lemma galileanChange_rotation (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : (galileanChange h ho h' ho').rotation =
      linearIsometryEquivToOrthogonal
        ((ho.axes F.timeOrigin).repr.symm.trans (ho'.axes F.timeOrigin).repr) := rfl

/-- The rotation or reflection turns the components of a vector in `F` into its components in
`F'`. -/
lemma galileanChange_rotation_smul (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) (w : EuclideanSpace ℝ (Fin d)) :
    (galileanChange h ho h' ho').rotation • (ho.axes F.timeOrigin).repr w =
      (ho'.axes F.timeOrigin).repr w := by
  rw [galileanChange_rotation, ← orthogonalToLinearIsometryEquiv_apply,
    orthogonalToLinearIsometryEquiv_right_inv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- The boost velocity is the velocity of `F` relative to `F'`, in components along the axes of
`F'`. -/
lemma galileanChange_velocity (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : (galileanChange h ho h' ho').velocity =
      (ho'.axes F.timeOrigin).repr (h.velocity - h'.velocity) := rfl

lemma galileanChange_spaceTranslation (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : (galileanChange h ho h' ho').spaceTranslation =
      (ho'.axes F.timeOrigin).repr (F.origin F.timeOrigin -ᵥ F'.origin F.timeOrigin) := rfl

lemma galileanChange_timeTranslation (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : (galileanChange h ho h' ho').timeTranslation =
      ⟨F.timeOrigin -ᵥ F'.timeOrigin⟩ := rfl

/-- The displacement between the origins of two inertial frames changes by the elapsed time
multiplied by their relative velocity. -/
lemma IsInertial.origin_vsub_origin (h : F.IsInertial) (h' : F'.IsInertial) (s t : Time) :
    F.origin t -ᵥ F'.origin t =
      (t -ᵥ s) • (h.velocity - h'.velocity) + (F.origin s -ᵥ F'.origin s) := by
  rw [smul_sub, ← h.origin_vsub_eq, ← h'.origin_vsub_eq, vsub_sub_vsub_comm, sub_add_cancel]

/-- The action of the Galilean group on space, in terms of vectors. -/
private lemma actSpace_basis_repr_symm (g : GalileanGroup d) (t : Time)
    (w : EuclideanSpace ℝ (Fin d)) :
    g.actSpace t (Space.basis.repr.symm w) =
      Space.basis.repr.symm (g.rotation • w + t.val • g.velocity + g.spaceTranslation) := by
  have h : Space.basis.repr.symm w -ᵥ (0 : Space d) = w := by ext i; simp
  ext i
  rw [GalileanGroup.actSpace_apply, h]
  simp

/-- The change of coordinates between two inertial orthonormal frames is a Galilean
transformation. -/
lemma coordChange_eq_galileanChange_smul (h : F.IsInertial) (ho : F.Orthonormal)
    (h' : F'.IsInertial) (ho' : F'.Orthonormal) (p : TimeAndSpace d) :
    F.coordChange F' p = galileanChange h ho h' ho' • p := by
  obtain ⟨⟨T, X⟩, rfl⟩ := F.eventCoord.surjective p
  rw [coordChange_eventCoord, ho.eventCoord_eq, ho'.eventCoord_eq, h.axes_eq ho T F.timeOrigin,
    h'.axes_eq ho' T F.timeOrigin, GalileanGroup.smul_mk, actSpace_basis_repr_symm]
  refine Prod.ext (Time.ext ?_) (congrArg Space.basis.repr.symm ?_)
  · simp [galileanChange_timeTranslation, timeEquiv_symm_apply, Time.vsub_eq_val]
  · rw [galileanChange_rotation_smul, galileanChange_velocity, galileanChange_spaceTranslation,
      timeEquiv_symm_apply, ← map_smul, ← map_add, ← map_add, add_assoc,
      ← h.origin_vsub_origin h' F.timeOrigin T, vsub_add_vsub_cancel]

/-!

## C. Identity, inverse and composition

-/

/-- The Galilean transformation from a frame to itself is the identity. -/
lemma galileanChange_self (h : F.IsInertial) (ho : F.Orthonormal) :
    galileanChange h ho h ho = 1 :=
  GalileanGroup.eq_of_forall_smul_eq fun p => by
    rw [← coordChange_eq_galileanChange_smul, coordChange_self, Equiv.refl_apply, one_smul]

/-- The Galilean transformation from `F` to `F'` followed by the one from `F'` to `F''` is the one
from `F` to `F''`. -/
lemma galileanChange_mul_galileanChange (h : F.IsInertial) (ho : F.Orthonormal)
    (h' : F'.IsInertial) (ho' : F'.Orthonormal) (h'' : F''.IsInertial) (ho'' : F''.Orthonormal) :
    galileanChange h' ho' h'' ho'' * galileanChange h ho h' ho' = galileanChange h ho h'' ho'' :=
  GalileanGroup.eq_of_forall_smul_eq fun p => by
    rw [mul_smul, ← coordChange_eq_galileanChange_smul, ← coordChange_eq_galileanChange_smul,
      ← coordChange_eq_galileanChange_smul, ← coordChange_trans F F' F'', Equiv.trans_apply]

/-- The Galilean transformation from `F'` to `F` is the inverse of the one from `F` to `F'`. -/
lemma inv_galileanChange (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) :
    (galileanChange h ho h' ho')⁻¹ = galileanChange h' ho' h ho :=
  inv_eq_of_mul_eq_one_left (by rw [galileanChange_mul_galileanChange, galileanChange_self])

/-!

## D. Common origin and handedness

-/

/-- Two inertial orthonormal frames have a common origin of time and space exactly if the Galilean
transformation between them contains no translation. -/
lemma hasCommonOrigin_iff (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : F.HasCommonOrigin F' ↔
      (galileanChange h ho h' ho').spaceTranslation = 0 ∧
        (galileanChange h ho h' ho').timeTranslation = 0 := by
  have ht : (galileanChange h ho h' ho').timeTranslation = 0 ↔ F.timeOrigin = F'.timeOrigin := by
    simp [galileanChange_timeTranslation, Time.ext_iff, Time.vsub_eq_val, sub_eq_zero]
  rw [ht]
  simp only [galileanChange_spaceTranslation, map_eq_zero_iff _ (LinearIsometryEquiv.injective _),
    vsub_eq_zero_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h2, h1], h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [h1, h2]⟩

/-- The Galilean transformation between two inertial orthonormal frames contains no reflection
exactly if their axes have the same handedness. -/
lemma det_galileanChange_eq_one_iff (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) :
    (galileanChange h ho h' ho').rotation.val.det = 1 ↔ F.SameHandedness F' := by
  have h1 : (galileanChange h ho h' ho').rotation.val.det =
      (ho'.axes F.timeOrigin).toBasis.det (ho.axes F.timeOrigin) := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [galileanChange_rotation, linearIsometryEquivToOrthogonal, LinearMap.toMatrix_apply,
      Module.Basis.toMatrix_apply, - Orthonormal.axes_toBasis]
  have h2 : F.SameHandedness F' ↔
      (F'.basis F.timeOrigin).orientation = (F.basis F.timeOrigin).orientation := by
    refine ⟨fun hs => (hs _).symm, fun hs t => ?_⟩
    rw [h.basis_constant t F.timeOrigin, h'.basis_constant t F.timeOrigin, hs]
  rw [h1, h2, Module.Basis.orientation_eq_iff_det_pos, ← ho.axes_toBasis, ← ho'.axes_toBasis,
    OrthonormalBasis.coe_toBasis]
  rcases (ho'.axes F.timeOrigin).det_to_matrix_orthonormalBasis_real (ho.axes F.timeOrigin) with
    h3 | h3 <;> rw [h3] <;> norm_num

/-!

## E. Every Galilean transformation is a change of coordinates

-/

/-- The axes of an orthonormal frame after a Galilean transformation. The components of a vector
along the new axes arise from those along the old ones by the rotation or reflection contained in
the transformation. -/
def Orthonormal.transformAxes (ho : F.Orthonormal) (g : GalileanGroup d) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  .ofRepr ((ho.axes F.timeOrigin).repr.trans (orthogonalToLinearIsometryEquiv g.rotation))

/-- The frame obtained from an orthonormal frame `F` by a Galilean transformation. If `F` is
inertial, then the Galilean transformation turns the coordinates of an event in `F` into those in
the new frame. -/
def Orthonormal.transform (ho : F.Orthonormal) (g : GalileanGroup d) : ReferenceFrame d where
  timeOrigin := (-g.timeTranslation.val) +ᵥ F.timeOrigin
  origin t := -((ho.transformAxes g).repr.symm
    (g.spaceTranslation + (t -ᵥ F.timeOrigin) • g.velocity)) +ᵥ F.origin t
  origin_smooth := Space.contMDiff_vadd
    ((ho.transformAxes g).repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_const.add
        ((Time.contMDiff_vsub F.timeOrigin ∞).smul contMDiff_const))).neg F.origin_smooth
  basis _ := (ho.transformAxes g).toBasis
  basis_smooth _ := contMDiff_const
  gram_matrix_constant _ _ := rfl

lemma Orthonormal.transform_orthonormal (ho : F.Orthonormal) (g : GalileanGroup d) :
    (ho.transform g).Orthonormal := fun _ => by
  simp [Orthonormal.transform]

lemma Orthonormal.transform_axes (ho : F.Orthonormal) (g : GalileanGroup d) (t : Time) :
    (ho.transform_orthonormal g).axes t = ho.transformAxes g := by
  refine DFunLike.coe_injective ?_
  rw [← OrthonormalBasis.coe_toBasis, axes_toBasis, ← OrthonormalBasis.coe_toBasis]
  rfl

/-- The frame obtained from an inertial orthonormal frame by a Galilean transformation is inertial.
Relative to the original frame it moves opposite to the boost velocity. -/
lemma IsInertial.exists_transform_velocity_eq (h : F.IsInertial) (ho : F.Orthonormal)
    (g : GalileanGroup d) : ∃ h' : (ho.transform g).IsInertial,
      h'.velocity = h.velocity + -((ho.transformAxes g).repr.symm g.velocity) :=
  h.of_relative_motion (fun t₁ t₂ => by
    simp only [Orthonormal.transform, vadd_vsub, map_add, map_smul]
    rw [← vsub_sub_vsub_cancel_right t₂ t₁ F.timeOrigin, sub_smul]
    module) fun _ _ => rfl

lemma IsInertial.transform_isInertial (h : F.IsInertial) (ho : F.Orthonormal)
    (g : GalileanGroup d) : (ho.transform g).IsInertial :=
  (h.exists_transform_velocity_eq ho g).choose

lemma IsInertial.transform_velocity (h : F.IsInertial) (ho : F.Orthonormal)
    (g : GalileanGroup d) : (h.transform_isInertial ho g).velocity =
      h.velocity + -((ho.transformAxes g).repr.symm g.velocity) :=
  (h.exists_transform_velocity_eq ho g).choose_spec

/-- The Galilean transformation from an inertial orthonormal frame to the frame obtained from it by
`g` is `g`. -/
lemma galileanChange_transform (h : F.IsInertial) (ho : F.Orthonormal) (g : GalileanGroup d) :
    galileanChange h ho (h.transform_isInertial ho g) (ho.transform_orthonormal g) = g := by
  refine GalileanGroup.ext ?_ ?_ ?_ ?_
  · rw [galileanChange_rotation, ho.transform_axes,
      ← orthogonalToLinearIsometryEquiv_left_inv g.rotation]
    congr 1
    ext1 w
    simp [Orthonormal.transformAxes]
  · simp [galileanChange_velocity, ho.transform_axes, h.transform_velocity]
  · rw [galileanChange_spaceTranslation, ho.transform_axes]
    simp [Orthonormal.transform, vsub_vadd_eq_vsub_sub]
  · ext
    simp [galileanChange_timeTranslation, Orthonormal.transform, Time.vsub_eq_val]

/-- Every element of the Galilean group is the Galilean transformation from a given inertial
orthonormal frame to some inertial orthonormal frame. -/
lemma exists_galileanChange_eq (h : F.IsInertial) (ho : F.Orthonormal) (g : GalileanGroup d) :
    ∃ (F' : ReferenceFrame d) (h' : F'.IsInertial) (ho' : F'.Orthonormal),
      galileanChange h ho h' ho' = g :=
  ⟨_, _, _, galileanChange_transform h ho g⟩

/-- Every element of the Galilean group is the change of coordinates from a given inertial
orthonormal frame to some inertial orthonormal frame. -/
lemma exists_coordChange_eq_smul (h : F.IsInertial) (ho : F.Orthonormal) (g : GalileanGroup d) :
    ∃ F' : ReferenceFrame d, F'.IsInertial ∧ F'.Orthonormal ∧ ∀ p, F.coordChange F' p = g • p := by
  obtain ⟨F', h', ho', rfl⟩ := exists_galileanChange_eq h ho g
  exact ⟨F', h', ho', coordChange_eq_galileanChange_smul h ho h' ho'⟩

end ClassicalMechanics.ReferenceFrame
