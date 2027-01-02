/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import PhyslibAlpha.Relativity.Poincare.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.InertialFrame.Basic

/-!

# Inertial frames and the Poincaré group

The changes of coordinates between the inertial frames of special relativity are the elements of the
Poincaré group.

## i. Overview

Observers in different inertial frames assign different coordinates to the same event. The change
of coordinates between two inertial frames is always a Poincaré transformation, that is, a Lorentz
transformation followed by a translation. A law of physics which is unchanged by the Poincaré group
therefore has the same form in every inertial frame.

The matrix of the Lorentz transformation contains the Minkowski products of the axes of
the two frames. The translation is given by the coordinates of the origin of the first frame in the
second one.

Conversely, every Poincaré transformation is the change of coordinates from a given frame to
exactly one frame. In this way the Poincaré group acts on the inertial frames.

The properties of the Lorentz transformation express relations between the two frames. The
transformation is orthochronous if the frames have the same orientation of time, and proper if their
axes have the same orientation in spacetime.

## ii. Key results

- `SpaceTime.InertialFrame.poincareChange` : The Poincaré transformation between two frames.
- `SpaceTime.InertialFrame.coordChange_eq_poincareChange_smul` : The change of coordinates between
  two frames is a Poincaré transformation.
- `SpaceTime.InertialFrame.poincareChange_mul_poincareChange` : The composition law.
- `SpaceTime.InertialFrame.transform_eventCoord` : A Poincaré transformation applied to a frame
  turns the coordinates in this frame into those in the new frame.
- `SpaceTime.InertialFrame.transform_transform` : Two Poincaré transformations applied to a frame
  one after the other have the same effect as their product.
- `SpaceTime.InertialFrame.existsUnique_poincareChange_eq` : Every Poincaré transformation leads
  from a given frame to exactly one frame.
- `SpaceTime.InertialFrame.lorentzChange_mem_restricted_iff` : The Lorentz transformation between
  two frames belongs to the restricted Lorentz group exactly if the frames have the same orientation
  of time and of spacetime.

## iii. Table of contents

- A. The Poincaré transformation between two frames
- B. Identity, inverse and composition
- C. Every Poincaré transformation is a change of coordinates
- D. Common origin and orientation

## iv. References

* S. M. Carroll, Lecture Notes on General Relativity (1997), Ch. 1, pp. 4-5, Eqs. (1.10)-(1.15),
  for translations and the Lorentz group <https://arxiv.org/pdf/gr-qc/9712019#page=11>,
  and p. 6 for the Poincaré group <https://arxiv.org/pdf/gr-qc/9712019#page=13>.
  The metric there has the opposite sign.
  [ref: Carroll1997]

-/

@[expose] public noncomputable section

open Lorentz Lorentz.Vector

namespace SpaceTime.InertialFrame

variable {d : ℕ} (F F' F'' : InertialFrame d)

/-!

## A. The Poincaré transformation between two frames

-/

/-- The Lorentz transformation which turns the components of a vector in the inertial frame `F` into
those in the inertial frame `F'`. -/
def lorentzChange : LorentzGroup d :=
  ⟨LinearMap.toMatrix Vector.basis Vector.basis
    (F.components.symm.trans F'.components : Vector d →ₗ[ℝ] Vector d),
    (isLorentz_iff_toMatrix_mem_lorentzGroup _).1 fun v w => by simp⟩

/-- The Lorentz transformation between two inertial frames turns the components of a vector in the
first frame into its components in the second one. -/
@[simp]
lemma lorentzChange_smul_components (v : Vector d) :
    lorentzChange F F' • F.components v = F'.components v := by
  ext i
  rw [smul_eq_mulVec, lorentzChange, ← map_apply_eq_basis_mulVec]
  simp

/-- The matrix elements of the Lorentz transformation between two inertial frames are the Minkowski
products of their axes, with a minus sign for the space axes of the second frame. -/
lemma lorentzChange_apply (μ ν : Fin 1 ⊕ Fin d) : (lorentzChange F F').1 μ ν =
    minkowskiMatrix μ μ * ⟪F'.basis μ, F.basis ν⟫ₘ := by
  rw [← components_apply]
  simp [lorentzChange, LinearMap.toMatrix_apply, basis_repr_apply]

/-- The time-time element of the Lorentz transformation between two inertial frames is the Minkowski
product of their time axes. -/
lemma lorentzChange_inl_0_inl_0 : (lorentzChange F F').1 (Sum.inl 0) (Sum.inl 0) =
    ⟪F.basis (Sum.inl 0), F'.basis (Sum.inl 0)⟫ₘ := by
  rw [lorentzChange_apply, minkowskiMatrix.inl_0_inl_0, one_mul, minkowskiProduct_symm]

/-- The Poincaré transformation from the coordinates in the inertial frame `F` to those in the
inertial frame `F'`. It consists of the Lorentz transformation between the components of vectors,
and of the coordinates in `F'` of the origin of `F`. -/
def poincareChange : PoincareGroup d where
  translation := F'.eventCoord F.origin
  lorentz := lorentzChange F F'

lemma poincareChange_translation :
    (poincareChange F F').translation = F'.eventCoord F.origin := rfl

lemma poincareChange_lorentz : (poincareChange F F').lorentz = lorentzChange F F' := rfl

/-- The change of coordinates between two inertial frames is a Poincaré transformation. -/
lemma coordChange_eq_poincareChange_smul (x : SpaceTime d) :
    F.coordChange F' x = poincareChange F F' • x := by
  obtain ⟨x, rfl⟩ := F.eventCoord.surjective x
  rw [coordChange_eventCoord, PoincareGroup.smul_def, poincareChange_lorentz,
    poincareChange_translation, eventCoord_apply, eventCoord_apply, eventCoord_apply,
    lorentzChange_smul_components, ← map_add, sub_add_sub_cancel]

/-!

## B. Identity, inverse and composition

-/

/-- The Poincaré transformation from an inertial frame to itself is the identity. -/
@[simp]
lemma poincareChange_self : poincareChange F F = 1 :=
  PoincareGroup.eq_of_forall_smul_eq fun x => by
    rw [← coordChange_eq_poincareChange_smul, coordChange_self, Equiv.refl_apply, one_smul]

/-- The Poincaré transformations from a first inertial frame to a second one and from the second to
a third one compose to the transformation from the first to the third. -/
lemma poincareChange_mul_poincareChange :
    poincareChange F' F'' * poincareChange F F' = poincareChange F F'' :=
  PoincareGroup.eq_of_forall_smul_eq fun x => by
    rw [mul_smul, ← coordChange_eq_poincareChange_smul, ← coordChange_eq_poincareChange_smul,
      ← coordChange_eq_poincareChange_smul, ← coordChange_trans F F' F'', Equiv.trans_apply]

/-- Exchanging two inertial frames inverts the Poincaré transformation between them. -/
lemma inv_poincareChange : (poincareChange F F')⁻¹ = poincareChange F' F :=
  inv_eq_of_mul_eq_one_left (by rw [poincareChange_mul_poincareChange, poincareChange_self])

/-!

## C. Every Poincaré transformation is a change of coordinates

-/

/-- The inertial frame obtained from the inertial frame `F` by a Poincaré transformation. The
Poincaré transformation turns the coordinates of an event in `F` into those in the new frame. -/
def transform (g : PoincareGroup d) : InertialFrame d where
  origin := F.eventCoord.symm (g⁻¹ • 0)
  basis := Vector.basis.map
    ((DistribMulAction.toLinearEquiv ℝ (Vector d) g.lorentz⁻¹).trans F.components.symm)
  minkowskiProduct_basis μ ν := by
    rw [← F.minkowskiProduct_components, ← minkowskiProduct_basis_basis]
    simp [- minkowskiProduct_basis_left, - minkowskiProduct_basis_right]

lemma transform_origin (g : PoincareGroup d) :
    (F.transform g).origin = F.eventCoord.symm (g⁻¹ • 0) := rfl

lemma transform_basis (g : PoincareGroup d) (μ : Fin 1 ⊕ Fin d) :
    (F.transform g).basis μ = F.components.symm (g.lorentz⁻¹ • Vector.basis μ) := by
  simp [transform]

/-- When a Poincaré transformation is applied to an inertial frame, the components of a vector
change by the Lorentz part of the transformation. -/
@[simp]
lemma transform_components (g : PoincareGroup d) (v : Vector d) :
    (F.transform g).components v = g.lorentz • F.components v := by
  have h : (F.transform g).components.symm =
      (DistribMulAction.toLinearEquiv ℝ (Vector d) g.lorentz⁻¹).trans F.components.symm :=
    Vector.basis.ext' fun μ => by rw [components_symm_basis, transform_basis]; rfl
  rw [← LinearEquiv.eq_symm_apply, h]
  simp

/-- When a Poincaré transformation is applied to an inertial frame, it turns the coordinates of an
event in the original frame into those in the new frame. -/
@[simp]
lemma transform_eventCoord (g : PoincareGroup d) (x : SpaceTime d) :
    (F.transform g).eventCoord x = g • F.eventCoord x := by
  rw [eventCoord_apply, transform_components, ← eventCoord_sub_eventCoord,
    transform_origin, Equiv.apply_symm_apply, ← PoincareGroup.smul_sub_smul,
    smul_inv_smul, sub_zero]

/-- The identity of the Poincaré group leaves every inertial frame unchanged. -/
@[simp]
lemma transform_one : F.transform 1 = F :=
  eventCoord_injective (by ext1 x; simp)

/-- Two Poincaré transformations applied to an inertial frame one after the other have the same
effect as their product. -/
lemma transform_transform (g h : PoincareGroup d) :
    (F.transform g).transform h = F.transform (h * g) :=
  eventCoord_injective (by ext1 x; simp [mul_smul])

/-- The change of coordinates from an inertial frame to the frame obtained from it by a Poincaré
transformation is that same Poincaré transformation. -/
@[simp]
lemma poincareChange_transform (g : PoincareGroup d) : poincareChange F (F.transform g) = g := by
  refine PoincareGroup.eq_of_forall_smul_eq fun x => ?_
  obtain ⟨x, rfl⟩ := F.eventCoord.surjective x
  rw [← coordChange_eq_poincareChange_smul, coordChange_eventCoord, transform_eventCoord]

/-- Every Poincaré transformation is the transformation from a given inertial frame to exactly one
inertial frame. -/
lemma existsUnique_poincareChange_eq (g : PoincareGroup d) :
    ∃! F' : InertialFrame d, poincareChange F F' = g := by
  refine ⟨F.transform g, F.poincareChange_transform g, fun F' h => eventCoord_injective ?_⟩
  ext1 x
  rw [← F.coordChange_eventCoord F', ← F.coordChange_eventCoord (F.transform g),
    coordChange_eq_poincareChange_smul, coordChange_eq_poincareChange_smul, h,
    poincareChange_transform]

/-!

## D. Common origin and orientation

-/

/-- Two inertial frames have the same origin exactly if the Poincaré transformation between them
contains no translation. -/
lemma poincareChange_translation_eq_zero_iff :
    (poincareChange F F').translation = 0 ↔ F.origin = F'.origin := by
  rw [poincareChange_translation, ← F'.eventCoord_origin, F'.eventCoord.injective.eq_iff]

/-- The Lorentz transformation between two inertial frames is orthochronous exactly if the frames
have the same orientation of time. -/
lemma isOrthochronous_lorentzChange_iff :
    LorentzGroup.IsOrthochronous (lorentzChange F F') ↔ F.SameTimeOrientation F' := by
  rw [SameTimeOrientation, ← lorentzChange_inl_0_inl_0]
  refine ⟨fun h1 => ?_, fun h1 => h1.le⟩
  linarith [(LorentzGroup.isOrthochronous_iff_ge_one _).1 h1]

variable {F F' F''} in
lemma SameTimeOrientation.trans (h : F.SameTimeOrientation F') (h' : F'.SameTimeOrientation F'') :
    F.SameTimeOrientation F'' := by
  rw [← isOrthochronous_lorentzChange_iff] at h h' ⊢
  rw [← poincareChange_lorentz, ← poincareChange_mul_poincareChange F F' F'']
  exact LorentzGroup.isOrthochronous_mul h' h

/-- The Lorentz transformation between two inertial frames is proper exactly if the axes of the
frames have the same orientation in spacetime. -/
lemma isProper_lorentzChange_iff :
    LorentzGroup.IsProper (lorentzChange F F') ↔ F.SameSpaceTimeOrientation F' := by
  have h : (lorentzChange F F').1.det = F'.basis.det F.basis := by
    rw [Module.Basis.det_apply]
    congr 1
    ext μ ν
    rw [lorentzChange_apply, ← components_apply]
    rw [components_apply_eq_repr, Module.Basis.toMatrix_apply]
  rw [LorentzGroup.IsProper, SameSpaceTimeOrientation, eq_comm (a := F.basis.orientation),
    Module.Basis.orientation_eq_iff_det_pos, ← h]
  rcases LorentzGroup.det_eq_one_or_neg_one (lorentzChange F F') with h1 | h1 <;>
    rw [h1] <;> norm_num

/-- The Lorentz transformation between two inertial frames belongs to the restricted Lorentz group
exactly if the frames have the same orientation of time and of spacetime. -/
lemma lorentzChange_mem_restricted_iff : lorentzChange F F' ∈ LorentzGroup.restricted d ↔
    F.SameTimeOrientation F' ∧ F.SameSpaceTimeOrientation F' := by
  rw [LorentzGroup.mem_restricted_iff, isOrthochronous_lorentzChange_iff,
    isProper_lorentzChange_iff, and_comm]

end SpaceTime.InertialFrame
