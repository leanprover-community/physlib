/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.SpaceAndTime.GalileanGroup.Basic
public import PhyslibAlpha.Relativity.LinearFrameTransformation.Basic
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!

# The linear Galilean transformations

The products of rotations and Galilean boosts are the transformations of determinant one which
preserve time and the distances between simultaneous events.

## i. Overview

The elements of the Galilean group which fix the origin of time and space act linearly on time and
space. This module studies the group of those which contain no reflection of space. It is the group
of the products of rotations and Galilean boosts. A second description of this group uses the
quantities which it preserves.

## ii. Key results

- `LinearFrameTransformation.IsGalilean` : The transformations preserving time and the distances
  between simultaneous events.
- `LinearFrameTransformation.galileanBoost` : The Galilean boost to a given velocity.
- `LinearFrameTransformation.properGalileanSubgroup` : The group of the products of rotations and
  Galilean boosts.
- `LinearFrameTransformation.mem_properGalileanSubgroup_iff` : The two descriptions of this
  group agree.

## iii. Table of contents

- A. Transformations preserving time and simultaneous distances
- B. Galilean boosts
- C. The group of the products of rotations and Galilean boosts

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Eq. (2.8).
  <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]

-/

@[expose] public section

open EuclideanGroup

namespace LinearFrameTransformation

variable {d : ℕ} {L M : LinearFrameTransformation d}

/-!

## A. Transformations preserving time and simultaneous distances

-/

/-- A transformation is Galilean if it preserves the time of every event, and the distances
between simultaneous events. Reflections of space are allowed. -/
structure IsGalilean (L : LinearFrameTransformation d) : Prop where
  /-- The time of every event is preserved. -/
  time_eq : ∀ p, (L p).1 = p.1
  /-- The distance of every event from a simultaneous event at the origin is preserved. -/
  norm_eq : ∀ x : Space d, ‖(L (0, x)).2‖ = ‖x‖

namespace IsGalilean

lemma apply_simultaneous (hL : IsGalilean L) (x : Space d) : L (0, x) = (0, (L (0, x)).2) :=
  Prod.ext (hL.time_eq _) rfl

lemma apply_unitTime (hL : IsGalilean L) : L unitTime = (1, (L unitTime).2) :=
  Prod.ext (hL.time_eq _) rfl

lemma mul (hL : IsGalilean L) (hM : IsGalilean M) : IsGalilean (L * M) :=
  ⟨fun p => (hL.time_eq _).trans (hM.time_eq p), fun x => by
    rw [mul_apply_eq_comp, hM.apply_simultaneous, hL.norm_eq, hM.norm_eq]⟩

lemma inv (hL : IsGalilean L) : IsGalilean L⁻¹ := by
  have h : ∀ p, (L⁻¹ p).1 = p.1 := fun p => by
    rw [← hL.time_eq (L⁻¹ p), apply_inv_apply]
  refine ⟨h, fun x => ?_⟩
  have h1 : L⁻¹ (0, x) = (0, (L⁻¹ (0, x)).2) := Prod.ext (h _) rfl
  rw [← hL.norm_eq, ← h1, apply_inv_apply]

lemma ofIsometry (R : Space d ≃ₗᵢ[ℝ] Space d) : IsGalilean (ofIsometry R) :=
  ⟨fun _ => rfl, fun x => by simp⟩

/-- A Galilean transformation which keeps a body at rest is an isometry of space. -/
lemma exists_eq_ofIsometry (hL : IsGalilean L) (h0 : (L unitTime).2 = 0) :
    ∃ R : Space d ≃ₗᵢ[ℝ] Space d, L = LinearFrameTransformation.ofIsometry R :=
  LinearFrameTransformation.exists_eq_ofIsometry (Prod.ext (hL.time_eq _) h0)
    (fun _ => hL.time_eq _) hL.norm_eq

end IsGalilean

/-!

## B. Galilean boosts

-/

/-- The Galilean boost to the velocity `v`, which maps `(t, x)` to `(t, x + t v)`. -/
noncomputable def galileanBoost (v : Space d) : LinearFrameTransformation d :=
  LinearEquiv.transvection
    (f := Time.toRealCLM.toLinearMap ∘ₗ LinearMap.fst ℝ Time (Space d)) (v := (0, v)) (by simp)

lemma galileanBoost_apply (v : Space d) (p : TimeAndSpace d) :
    galileanBoost v p = (p.1, p.2 + p.1.val • v) := by
  rw [galileanBoost, LinearEquiv.transvection.apply]
  ext <;> simp [Time.toRealCLM]

lemma det_galileanBoost (v : Space d) : LinearEquiv.det (galileanBoost v) = 1 := by
  simp [galileanBoost]

lemma isGalilean_galileanBoost (v : Space d) : IsGalilean (galileanBoost v) :=
  ⟨fun p => by rw [galileanBoost_apply], fun x => by simp [galileanBoost_apply]⟩

/-- Every Galilean transformation is an isometry of space followed by a boost. -/
lemma IsGalilean.exists_eq_galileanBoost_mul (hL : IsGalilean L) :
    ∃ (v : Space d) (R : Space d ≃ₗᵢ[ℝ] Space d),
      L = galileanBoost v * LinearFrameTransformation.ofIsometry R := by
  have h1 : galileanBoost (L unitTime).2 unitTime = L unitTime := by
    rw [galileanBoost_apply, hL.apply_unitTime]
    simp
  have h2 : (galileanBoost (L unitTime).2)⁻¹ (L unitTime) = unitTime := by
    nth_rewrite 2 [← h1]
    rw [inv_apply_apply]
  obtain ⟨R, hR⟩ := ((isGalilean_galileanBoost (L unitTime).2).inv.mul hL).exists_eq_ofIsometry
    (by rw [mul_apply_eq_comp, h2, unitTime_snd])
  exact ⟨_, R, by rw [← hR, mul_inv_cancel_left]⟩

/-!

## C. The group of the products of rotations and Galilean boosts

-/

/-- The group of the Galilean transformations fixing the origin of time and space and containing
no reflection of space. Its elements are the products of rotations and Galilean boosts. -/
def properGalileanSubgroup (d : ℕ) : Subgroup (LinearFrameTransformation d) where
  carrier := {L | ∃ g : GalileanGroup d, g.spaceTranslation = 0 ∧ g.timeTranslation = 0 ∧
    g.rotation.val.det = 1 ∧ ∀ p, L p = g • p}
  one_mem' := ⟨1, rfl, rfl, by simp, fun p => (one_smul _ p).symm⟩
  mul_mem' := by
    rintro L M ⟨g, h1, h2, h3, h4⟩ ⟨k, k1, k2, k3, k4⟩
    exact ⟨g * k, by simp [h1, k1, k2], by simp [h2, k2], by simp [h3, k3],
      fun p => by rw [mul_apply_eq_comp, k4, h4, mul_smul]⟩
  inv_mem' := by
    rintro L ⟨g, h1, h2, h3, h4⟩
    refine ⟨g⁻¹, by simp [h1, h2], by simp [h2], ?_, fun p => L.injective ?_⟩
    · have h : g.rotation⁻¹.val.det * g.rotation.val.det = 1 := by
        rw [← Matrix.det_mul, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
          Matrix.det_one]
      rwa [h3, mul_one] at h
    · rw [apply_inv_apply, h4, smul_inv_smul]

lemma mem_properGalileanSubgroup : L ∈ properGalileanSubgroup d ↔
    ∃ g : GalileanGroup d, g.spaceTranslation = 0 ∧ g.timeTranslation = 0 ∧
      g.rotation.val.det = 1 ∧ ∀ p, L p = g • p := Iff.rfl

/-- An isometry of space followed by a boost acts as an element of the Galilean group. -/
lemma galileanBoost_mul_ofIsometry_apply (v : Space d) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (p : TimeAndSpace d) : (galileanBoost v * ofIsometry (isometryOfOrthogonal Q)) p =
      (⟨Q, Space.basis.repr v, 0, 0⟩ : GalileanGroup d) • p := by
  rw [mul_apply_eq_comp, galileanBoost_apply]
  ext i
  · simp
  · simp [isometryOfOrthogonal_apply]

/-- The products of rotations and Galilean boosts are the transformations of determinant one
which preserve time and the distances between simultaneous events. -/
lemma mem_properGalileanSubgroup_iff :
    L ∈ properGalileanSubgroup d ↔ IsGalilean L ∧ LinearEquiv.det L = 1 := by
  constructor
  · rintro ⟨⟨Q, v, a, b⟩, h1, h2, h3, h4⟩
    obtain rfl : a = 0 := h1
    obtain rfl : b = 0 := h2
    obtain ⟨v, rfl⟩ := Space.basis.repr.surjective v
    obtain rfl : L = galileanBoost v * ofIsometry (isometryOfOrthogonal Q) :=
      LinearEquiv.ext fun p => by rw [h4, galileanBoost_mul_ofIsometry_apply]
    refine ⟨(isGalilean_galileanBoost v).mul (IsGalilean.ofIsometry _), ?_⟩
    rw [map_mul, det_galileanBoost, one_mul, det_ofIsometry_eq_one_iff, det_isometryOfOrthogonal]
    exact h3
  · rintro ⟨h1, h2⟩
    obtain ⟨v, R, rfl⟩ := h1.exists_eq_galileanBoost_mul
    obtain ⟨Q, rfl⟩ := isometryOfOrthogonal_surjective R
    rw [map_mul, det_galileanBoost, one_mul, det_ofIsometry_eq_one_iff,
      det_isometryOfOrthogonal] at h2
    exact ⟨_, rfl, rfl, h2, galileanBoost_mul_ofIsometry_apply v Q⟩

lemma ofIsometry_mem_properGalileanSubgroup {R : Space d ≃ₗᵢ[ℝ] Space d}
    (hR : LinearMap.det R.toLinearMap = 1) : ofIsometry R ∈ properGalileanSubgroup d :=
  mem_properGalileanSubgroup_iff.2 ⟨IsGalilean.ofIsometry R, (det_ofIsometry_eq_one_iff R).2 hR⟩

end LinearFrameTransformation
