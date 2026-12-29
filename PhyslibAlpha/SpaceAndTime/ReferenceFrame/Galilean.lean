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
coordinates from a given inertial orthonormal frame to some other one.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.galileanChange` : The element of the Galilean group which
  relates two inertial orthonormal frames.
- `ClassicalMechanics.ReferenceFrame.coordChange_eq_galileanChange_smul` : It acts as the change of
  coordinates.
- `ClassicalMechanics.ReferenceFrame.galileanChange_mul_galileanChange` : Successive changes of
  frame multiply.
- `ClassicalMechanics.ReferenceFrame.exists_coordChange_eq_smul` : Every element of the Galilean
  group is the change of coordinates to some inertial orthonormal frame.
- `ClassicalMechanics.ReferenceFrame.det_galileanChange_eq_one_iff` : It contains no reflection
  exactly if the axes have the same handedness.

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

/-- The element of the Galilean group which relates two inertial orthonormal frames `F` and `F'`. It
consists of the rotation or reflection which turns the components of a vector in `F` into those in
`F'`, of the velocity of `F` relative to `F'`, and of the coordinates in `F'` of the time origin of
`F` and of its spatial origin at that time. -/
def galileanChange (h : F.IsInertial) (ho : F.Orthonormal) (h' : F'.IsInertial)
    (ho' : F'.Orthonormal) : GalileanGroup d where
  rotation := linearIsometryEquivToOrthogonal
    ((ho.axes F.timeOrigin).repr.symm.trans (ho'.axes F.timeOrigin).repr)
  velocity := (ho'.axes F.timeOrigin).repr (h.velocity - h'.velocity)
  spaceTranslation :=
    (ho'.axes F.timeOrigin).repr (F.origin F.timeOrigin -ᵥ F'.origin F.timeOrigin)
  timeTranslation := ⟨F.timeOrigin -ᵥ F'.timeOrigin⟩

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
  · simp [galileanChange, timeEquiv, Time.vsub_eq_val]
  · simp only [galileanChange]
    rw [← orthogonalToLinearIsometryEquiv_apply,
      orthogonalToLinearIsometryEquiv_right_inv]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← map_smul, ← map_add, ← map_add]
    congr 1
    have h1 := h.origin_vsub_eq F.timeOrigin T
    have h2 := h'.origin_vsub_eq F.timeOrigin T
    rw [show F.timeEquiv.symm T = T -ᵥ F.timeOrigin from rfl, smul_sub, ← h1, ← h2]
    rw [← vsub_add_vsub_cancel X (F.origin T) (F'.origin T),
      ← vsub_add_vsub_cancel (F.origin T) (F.origin F.timeOrigin) (F'.origin T),
      ← vsub_sub_vsub_cancel_right (F.origin F.timeOrigin) (F'.origin T) (F'.origin F.timeOrigin)]
    abel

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
    simp [galileanChange, Time.ext_iff, Time.vsub_eq_val, sub_eq_zero]
  rw [ht]
  simp only [galileanChange, map_eq_zero_iff _ (LinearIsometryEquiv.injective _),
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
    simp [galileanChange, linearIsometryEquivToOrthogonal, LinearMap.toMatrix_apply,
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

/-- The displacement of a smoothly moving point by a smooth vector is smooth. -/
private lemma contMDiff_vadd_space {u : Time → EuclideanSpace ℝ (Fin d)} {o : Time → Space d}
    (hu : ContMDiff 𝓘(ℝ) (𝓡 d) ∞ u) (ho : ContMDiff 𝓘(ℝ) (𝓡 d) ∞ o) :
    ContMDiff 𝓘(ℝ) (𝓡 d) ∞ (fun t => u t +ᵥ o t) := by
  rw [contMDiff_iff] at hu ho ⊢
  refine ⟨hu.1.vadd ho.1, fun t x => ?_⟩
  have h := (hu.2 t 0).add (ho.2 t x)
  simp only [mfld_simps] at h ⊢
  exact h

/-- Every element of the Galilean group relates a given inertial orthonormal frame to some inertial
orthonormal frame. -/
lemma exists_galileanChange_eq (h : F.IsInertial) (ho : F.Orthonormal) (g : GalileanGroup d) :
    ∃ (F' : ReferenceFrame d) (h' : F'.IsInertial) (ho' : F'.Orthonormal),
      galileanChange h ho h' ho' = g := by
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    .ofRepr ((ho.axes F.timeOrigin).repr.trans
      (orthogonalToLinearIsometryEquiv g.rotation))
  let F' : ReferenceFrame d :=
    { timeOrigin := (-g.timeTranslation.val) +ᵥ F.timeOrigin
      origin := fun t => -(b.repr.symm (g.spaceTranslation + (t -ᵥ F.timeOrigin) • g.velocity)) +ᵥ
        F.origin t
      origin_smooth := contMDiff_vadd_space
        (((b.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
          (contMDiff_const.add ((Time.contMDiff_vsub F.timeOrigin ∞).smul contMDiff_const))).neg))
        F.origin_smooth
      basis := fun _ => b.toBasis
      basis_smooth := fun _ => contMDiff_const
      gram_matrix_constant := fun _ _ => rfl }
  have ho' : F'.Orthonormal := fun t => by simp [F']
  obtain ⟨h', hv⟩ := h.of_relative_motion (other := F') (u := -(b.repr.symm g.velocity))
    (fun t₁ t₂ => by
      simp only [F', vadd_vsub, map_add, map_smul]
      rw [← vsub_sub_vsub_cancel_right t₂ t₁ F.timeOrigin, sub_smul]
      module) (fun _ _ => rfl)
  have hb : ∀ t, ho'.axes t = b := fun t =>
    DFunLike.coe_injective (by
      rw [← OrthonormalBasis.coe_toBasis, ho'.axes_toBasis, ← OrthonormalBasis.coe_toBasis])
  refine ⟨F', h', ho', GalileanGroup.ext ?_ ?_ ?_ ?_⟩
  · simp only [galileanChange, hb]
    rw [← orthogonalToLinearIsometryEquiv_left_inv g.rotation]
    congr 1
    ext1 w
    simp [b]
  · simp [galileanChange, hb, hv]
  · simp only [galileanChange, hb]
    simp [F', vsub_vadd_eq_vsub_sub]
  · ext
    simp [galileanChange, F', Time.vsub_eq_val]

/-- Every element of the Galilean group is the change of coordinates from a given inertial
orthonormal frame to some inertial orthonormal frame. -/
lemma exists_coordChange_eq_smul (h : F.IsInertial) (ho : F.Orthonormal) (g : GalileanGroup d) :
    ∃ F' : ReferenceFrame d, F'.IsInertial ∧ F'.Orthonormal ∧ ∀ p, F.coordChange F' p = g • p := by
  obtain ⟨F', h', ho', rfl⟩ := exists_galileanChange_eq h ho g
  exact ⟨F', h', ho', coordChange_eq_galileanChange_smul h ho h' ho'⟩

end ClassicalMechanics.ReferenceFrame
