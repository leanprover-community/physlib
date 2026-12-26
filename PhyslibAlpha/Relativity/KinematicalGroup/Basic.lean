/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.LinearFrameTransformation.Galilean
public import PhyslibAlpha.Relativity.LinearFrameTransformation.Lorentz

/-!

# Kinematical groups

The groups of linear transformations between inertial frames, defined by the principle of
relativity and the isotropy of space.

## i. Overview

Consider all inertial frames with a common origin of time and space. The principle of relativity
says that the transformations between them form a group. The transformations are assumed to be
linear. The isotropy of space says that the group contains the rotations. All frames use the same
units of time and length, the same direction of time and spatial axes of the same handedness. It is
assumed that two frames at rest relative to each other can then only differ by a rotation.

A `KinematicalGroup` is a group of linear transformations of time and space with these properties.
No postulate about light is made, and nothing is assumed about the velocity of the inverse
transformation or about the continuity of the group.

The rotations alone, the products of rotations and Galilean boosts, and the restricted Lorentz
transformations are examples. That there are no others in three or more space dimensions is shown
in `PhyslibAlpha.Relativity.KinematicalGroup.Classification`.

## ii. Key results

- `KinematicalGroup` : The groups of transformations between inertial frames.
- `KinematicalGroup.rotations` : The rotations as a kinematical group.
- `KinematicalGroup.galilean` : The rotations and Galilean boosts as a kinematical group.
- `KinematicalGroup.lorentz` : The restricted Lorentz transformations as a kinematical group.
- `KinematicalGroup.exists_eq_mul_ofIsometry` : Transformations with the same velocity differ by a
  rotation.

## iii. Table of contents

- A. Kinematical groups
- B. Examples
- C. Frames at rest relative to each other

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Section 3.
  The two postulates together are the axiom (3.4) there.
  <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]

-/

@[expose] public section

open LinearFrameTransformation

/-!

## A. Kinematical groups

-/

/-- A kinematical group in `d` space dimensions is a group of linear transformations between
inertial frames. It contains the rotations of space, and only the rotations relate frames at rest
relative to each other. This excludes reflections of space, the reversal of time and changes of the
units of time and length. -/
@[ext]
structure KinematicalGroup (d : ℕ := 3) where
  /-- The group of the transformations between the inertial frames. -/
  toSubgroup : Subgroup (LinearFrameTransformation d)
  /-- Isotropy of space, by which every rotation of a frame gives a frame. -/
  rotationSubgroup_le : rotationSubgroup d ≤ toSubgroup
  /-- Two frames at rest relative to each other differ by a rotation of space. -/
  mem_rotationSubgroup_of_rest : ∀ L ∈ toSubgroup, (L unitTime).2 = 0 → L ∈ rotationSubgroup d

namespace KinematicalGroup

variable {d : ℕ}

/-!

## B. Examples

-/

/-- The rotations of space as a kinematical group. All its frames are at rest relative to each
other. -/
def rotations (d : ℕ) : KinematicalGroup d where
  toSubgroup := rotationSubgroup d
  rotationSubgroup_le := le_rfl
  mem_rotationSubgroup_of_rest _ hL _ := hL

/-- The products of rotations and Galilean boosts as a kinematical group. -/
def galilean (d : ℕ) : KinematicalGroup d where
  toSubgroup := galileanSubgroup d
  rotationSubgroup_le L hL := by
    obtain ⟨R, hR, rfl⟩ := mem_rotationSubgroup_iff.1 hL
    exact mem_galileanSubgroup_iff.2
      ⟨IsGalilean.ofIsometry R, (det_ofIsometry_eq_one_iff R).2 hR⟩
  mem_rotationSubgroup_of_rest L hL h0 := by
    obtain ⟨h1, h2⟩ := mem_galileanSubgroup_iff.1 hL
    obtain ⟨R, rfl⟩ := h1.exists_eq_ofIsometry h0
    exact mem_rotationSubgroup_iff.2 ⟨R, (det_ofIsometry_eq_one_iff R).1 h2, rfl⟩

/-- The restricted Lorentz transformations with speed of light `c` as a kinematical group. -/
def lorentz (d : ℕ) (c : SpeedOfLight) : KinematicalGroup d where
  toSubgroup := lorentzSubgroup d c
  rotationSubgroup_le L hL := by
    obtain ⟨R, hR, rfl⟩ := mem_rotationSubgroup_iff.1 hL
    exact mem_lorentzSubgroup_iff.2 ⟨PreservesInterval.ofIsometry R, by simp,
      (det_ofIsometry_eq_one_iff R).2 hR⟩
  mem_rotationSubgroup_of_rest L hL h0 := by
    obtain ⟨h1, h2, h3⟩ := mem_lorentzSubgroup_iff.1 hL
    have h4 : (L unitTime).1.val = 1 := by
      have h := h1.sq_sub_eq_one
      rw [h0, norm_zero] at h
      nlinarith
    obtain ⟨R, rfl⟩ := h1.exists_eq_ofIsometry
      (one_div_ne_zero (pow_ne_zero 2 c.val_ne_zero))
      (Prod.ext (Time.ext (h4.trans Time.one_val.symm)) h0)
    exact mem_rotationSubgroup_iff.2 ⟨R, (det_ofIsometry_eq_one_iff R).1 h3, rfl⟩

/-!

## C. Frames at rest relative to each other

-/

variable (G : KinematicalGroup d) {L : LinearFrameTransformation d}

lemma ofIsometry_mem {R : Space d ≃ₗᵢ[ℝ] Space d} (hR : LinearMap.det R.toLinearMap = 1) :
    ofIsometry R ∈ G.toSubgroup :=
  G.rotationSubgroup_le (mem_rotationSubgroup_iff.2 ⟨R, hR, rfl⟩)

/-- A transformation between two frames at rest relative to each other is a rotation. -/
lemma exists_eq_ofIsometry (hL : L ∈ G.toSubgroup) (h : (L unitTime).2 = 0) :
    ∃ R : Space d ≃ₗᵢ[ℝ] Space d, LinearMap.det R.toLinearMap = 1 ∧ L = ofIsometry R :=
  mem_rotationSubgroup_iff.1 (G.mem_rotationSubgroup_of_rest L hL h)

/-- Clocks at rest relative to each other run at the same rate. -/
lemma apply_unitTime_eq_self (hL : L ∈ G.toSubgroup) (h : (L unitTime).2 = 0) :
    L unitTime = unitTime := by
  obtain ⟨R, -, rfl⟩ := G.exists_eq_ofIsometry hL h
  exact ofIsometry_unitTime R

/-- Suppose that two frames move with the same velocity in a third frame. Then their clocks run at
the same rate, and the transformations from them to the third frame differ by a rotation. -/
lemma exists_eq_mul_ofIsometry {M : LinearFrameTransformation d} (hL : L ∈ G.toSubgroup)
    (hM : M ∈ G.toSubgroup) {s : ℝ} (h : L unitTime = s • M unitTime) :
    s = 1 ∧ ∃ R : Space d ≃ₗᵢ[ℝ] Space d, LinearMap.det R.toLinearMap = 1 ∧
      L = M * ofIsometry R := by
  have h1 : (M⁻¹ * L) unitTime = s • unitTime := by
    rw [mul_apply_eq_comp, h, map_smul, inv_apply_apply]
  have h2 : ((M⁻¹ * L) unitTime).2 = 0 := by simp [h1]
  have hmem := mul_mem (inv_mem hM) hL
  obtain ⟨R, hdet, hR⟩ := G.exists_eq_ofIsometry hmem h2
  refine ⟨?_, R, hdet, by rw [← hR, mul_inv_cancel_left]⟩
  have h3 := G.apply_unitTime_eq_self hmem h2
  rw [h1] at h3
  simpa using congrArg (fun p => p.1.val) h3

end KinematicalGroup
