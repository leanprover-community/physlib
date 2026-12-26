/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.Relativity.LinearFrameTransformation.Interval

/-!

# The restricted Lorentz group acting on time and space

The restricted Lorentz transformations with speed of light `c` are the transformations of
determinant one which preserve the interval `t² - |x|² / c²` and the direction of time.

## i. Overview

For a speed of light `c` the restricted Lorentz group acts on `TimeAndSpace d` through the
identification `SpaceTime.toTimeAndSpace c` of spacetime with time and space. This module describes
the resulting group of linear transformations by the quantities which it preserves.

## ii. Key results

- `LinearFrameTransformation.restrictedLorentzSubgroup` : The restricted Lorentz group with speed of
  light `c`, acting on time and space.
- `LinearFrameTransformation.toSpaceTime` : A transformation of time and space as a transformation
  of spacetime.
- `LinearFrameTransformation.isLorentz_toSpaceTime_iff` : Preserving the interval means preserving
  the Minkowski product.
- `LinearFrameTransformation.mem_restrictedLorentzSubgroup_iff` : The description of the
  restricted Lorentz group by the interval.

## iii. Table of contents

- A. The restricted Lorentz group on time and space
- B. Transformations of time and space on spacetime
- C. Description by the interval

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Eq. (2.6).
  <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]

-/

@[expose] public section

namespace LinearFrameTransformation

variable {d : ℕ} {L M : LinearFrameTransformation d}

/-!

## A. The restricted Lorentz group on time and space

-/

/-- The restricted Lorentz group with speed of light `c`, acting on time and space. -/
def restrictedLorentzSubgroup (d : ℕ) (c : SpeedOfLight) :
    Subgroup (LinearFrameTransformation d) where
  carrier := {L | ∃ Λ ∈ LorentzGroup.restricted d, ∀ x : SpaceTime d,
    L (SpaceTime.toTimeAndSpace c x) = SpaceTime.toTimeAndSpace c (Λ • x)}
  one_mem' := ⟨1, one_mem _, fun x => by rw [one_smul]; rfl⟩
  mul_mem' := by
    rintro L M ⟨Λ, hΛ, h⟩ ⟨Λ', hΛ', h'⟩
    exact ⟨Λ * Λ', mul_mem hΛ hΛ', fun x => by rw [mul_apply_eq_comp, h', h, mul_smul]⟩
  inv_mem' := by
    rintro L ⟨Λ, hΛ, h⟩
    refine ⟨Λ⁻¹, inv_mem hΛ, fun x => L.injective ?_⟩
    rw [apply_inv_apply, h, smul_inv_smul]

lemma mem_restrictedLorentzSubgroup {c : SpeedOfLight} : L ∈ restrictedLorentzSubgroup d c ↔
    ∃ Λ ∈ LorentzGroup.restricted d, ∀ x : SpaceTime d,
      L (SpaceTime.toTimeAndSpace c x) = SpaceTime.toTimeAndSpace c (Λ • x) := Iff.rfl

/-!

## B. Transformations of time and space on spacetime

-/

/-- A linear transformation of time and space as a linear map of spacetime, with speed of
light `c`. -/
noncomputable def toSpaceTime (c : SpeedOfLight) (L : LinearFrameTransformation d) :
    SpaceTime d ≃ₗ[ℝ] SpaceTime d :=
  (SpaceTime.toTimeAndSpace c).toLinearEquiv.trans
    (L.trans (SpaceTime.toTimeAndSpace c).symm.toLinearEquiv)

lemma toTimeAndSpace_toSpaceTime (c : SpeedOfLight) (L : LinearFrameTransformation d)
    (x : SpaceTime d) : SpaceTime.toTimeAndSpace c (toSpaceTime c L x) =
      L (SpaceTime.toTimeAndSpace c x) := by
  simp [toSpaceTime]

lemma det_toSpaceTime (c : SpeedOfLight) (L : LinearFrameTransformation d) :
    LinearMap.det (toSpaceTime c L : SpaceTime d →ₗ[ℝ] SpaceTime d) =
      LinearMap.det (L : (TimeAndSpace d) →ₗ[ℝ] (TimeAndSpace d)) :=
  LinearMap.det_conj _ (SpaceTime.toTimeAndSpace c).symm.toLinearEquiv

/-- The Minkowski product of an event with itself is `c² (t² - |x|² / c²)`. -/
lemma minkowskiProduct_self_eq (c : SpeedOfLight) (x : SpaceTime d) :
    Lorentz.Vector.minkowskiProduct x x =
      c.val ^ 2 * interval (1 / c.val ^ 2) (SpaceTime.toTimeAndSpace c x) := by
  obtain ⟨⟨t, y⟩, rfl⟩ := (SpaceTime.toTimeAndSpace c).symm.surjective x
  have hc := c.val_ne_zero
  rw [interval_eq, Lorentz.Vector.minkowskiProduct_toCoord, ContinuousLinearEquiv.apply_symm_apply,
    Space.norm_sq_eq]
  simp only [SpaceTime.toTimeAndSpace_symm_apply_inl,
    SpaceTime.toTimeAndSpace_symm_apply_inr]
  field_simp

/-- A transformation preserves the interval `t² - |x|² / c²` exactly when it preserves the
Minkowski product of spacetime. -/
lemma isLorentz_toSpaceTime_iff {c : SpeedOfLight} :
    Lorentz.Vector.IsLorentz (toSpaceTime c L : SpaceTime d →ₗ[ℝ] SpaceTime d) ↔
      PreservesInterval (1 / c.val ^ 2) L := by
  have hc : c.val ^ 2 ≠ 0 := pow_ne_zero 2 c.val_ne_zero
  constructor
  · intro h p
    have h1 := h ((SpaceTime.toTimeAndSpace c).symm p) ((SpaceTime.toTimeAndSpace c).symm p)
    rw [minkowskiProduct_self_eq c, minkowskiProduct_self_eq c] at h1
    simpa [toTimeAndSpace_toSpaceTime, hc] using h1
  · intro h x y
    have h1 : ∀ z : SpaceTime d,
        Lorentz.Vector.minkowskiProduct (toSpaceTime c L z) (toSpaceTime c L z) =
          Lorentz.Vector.minkowskiProduct z z := fun z => by
      rw [minkowskiProduct_self_eq c, minkowskiProduct_self_eq c, toTimeAndSpace_toSpaceTime, h]
    have h2 := h1 (x + y)
    rw [map_add, Lorentz.Vector.minkowskiProduct_add_self,
      Lorentz.Vector.minkowskiProduct_add_self, h1, h1] at h2
    simp only [LinearEquiv.coe_toLinearMap]
    linarith

lemma toMatrix_toSpaceTime_inl (c : SpeedOfLight) (L : LinearFrameTransformation d) :
    LinearMap.toMatrix Lorentz.Vector.basis Lorentz.Vector.basis
      (toSpaceTime c L : SpaceTime d →ₗ[ℝ] SpaceTime d) (Sum.inl 0) (Sum.inl 0) =
        (L unitTime).1.val := by
  have hc := c.val_ne_zero
  rw [LinearMap.toMatrix_apply, Lorentz.Vector.basis_repr_apply]
  simp only [toSpaceTime, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, SpaceTime.toTimeAndSpace_basis_inl', map_smul]
  rw [← unitTime, Lorentz.Vector.apply_smul, ← Prod.mk.eta (p := L unitTime),
    SpaceTime.toTimeAndSpace_symm_apply_inl]
  field_simp

/-- A transformation acts on spacetime as the Lorentz transformation `Λ` exactly when `Λ` is its
matrix. -/
lemma toSpaceTime_eq_smul_iff {c : SpeedOfLight} (Λ : LorentzGroup d) :
    (∀ x, toSpaceTime c L x = Λ • x) ↔ LinearMap.toMatrix Lorentz.Vector.basis
      Lorentz.Vector.basis (toSpaceTime c L : SpaceTime d →ₗ[ℝ] SpaceTime d) = Λ.1 := by
  constructor
  · intro h
    ext i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, h, Lorentz.Vector.basis_repr_apply,
      Lorentz.Vector.smul_eq_sum]
    simp [Lorentz.Vector.basis_apply, - Fintype.sum_sum_type]
  · intro h x
    ext i
    rw [Lorentz.Vector.smul_eq_mulVec, ← h]
    exact congrFun (Lorentz.Vector.map_apply_eq_basis_mulVec _ x) i

/-!

## C. Description by the interval

-/

/-- The restricted Lorentz transformations with speed of light `c` are the transformations of
determinant one which preserve the interval `t² - |x|² / c²` and the direction of time. -/
lemma mem_restrictedLorentzSubgroup_iff {c : SpeedOfLight} : L ∈ restrictedLorentzSubgroup d c ↔
    PreservesInterval (1 / c.val ^ 2) L ∧ 0 < (L unitTime).1.val ∧ LinearEquiv.det L = 1 := by
  have h0 : LinearEquiv.det L = 1 ↔ (LinearMap.toMatrix Lorentz.Vector.basis Lorentz.Vector.basis
      (toSpaceTime c L : SpaceTime d →ₗ[ℝ] SpaceTime d)).det = 1 := by
    rw [LinearMap.det_toMatrix, det_toSpaceTime, ← Units.val_inj, LinearEquiv.coe_det,
      Units.val_one]
  rw [← isLorentz_toSpaceTime_iff, Lorentz.Vector.isLorentz_iff_toMatrix_mem_lorentzGroup, h0,
    ← toMatrix_toSpaceTime_inl c]
  constructor
  · rintro ⟨Λ, hΛ, h⟩
    have h1 : LinearMap.toMatrix Lorentz.Vector.basis Lorentz.Vector.basis
        (toSpaceTime c L : SpaceTime d →ₗ[ℝ] SpaceTime d) = Λ.1 :=
      (toSpaceTime_eq_smul_iff Λ).1 fun x => (SpaceTime.toTimeAndSpace c).injective <| by
        rw [toTimeAndSpace_toSpaceTime, h]
    rw [h1]
    exact ⟨Λ.2, by linarith [(LorentzGroup.isOrthochronous_iff_ge_one Λ).1 hΛ.2], hΛ.1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨_, h1⟩, ⟨h3, h2.le⟩, fun x => ?_⟩
    rw [← toTimeAndSpace_toSpaceTime, (toSpaceTime_eq_smul_iff ⟨_, h1⟩).2 rfl x]

end LinearFrameTransformation
