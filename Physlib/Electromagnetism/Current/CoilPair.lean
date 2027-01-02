/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Physlib.Electromagnetism.Current.CircularCoil

/-!
# The Helmholtz condition for a pair of circular coils

We determine the spacing that cancels the second axial derivative of the field at the midpoint.

## i. Overview

Two identical coaxial loops carry the same current in the same direction.
Their fields add on the common axis. Reflection symmetry makes the first derivative
vanish at the midpoint for any separation. For nonzero current the second derivative
vanishes precisely when the separation equals the radius, the Helmholtz configuration.

## ii. Key results

- `Electromagnetism.CoilPair.hasDerivAt_axialField_zero` gives the zero slope at the midpoint.
- `Electromagnetism.CoilPair.hasDerivAt_deriv_axialField_zero` gives the second derivative.
- `Electromagnetism.CoilPair.deriv_deriv_axialField_zero_eq_zero_iff` characterizes the
  Helmholtz separation.

## iii. Table of contents

- A. The axial field of two coaxial loops
- B. The Helmholtz condition

## iv. References

* None.
-/

@[expose] public noncomputable section

namespace Electromagnetism

open Real

/-!

## A. The axial field of two coaxial loops

-/

/-- Two identical circular loops centered symmetrically about the origin on the z-axis. -/
structure CoilPair where
  /-- The common radius and signed current of both loops. -/
  coil : CircularCoil
  /-- Distance between the centers of the two loops. -/
  separation : ℝ
  separation_pos : 0 < separation

namespace CoilPair

variable (P : CoilPair) (𝓕 : FreeSpace)

/-- The signed axial field at height `z` measured from the midpoint, obtained by superposition. -/
def axialField (z : ℝ) : ℝ :=
  P.coil.magneticFieldOnAxis 𝓕 (z + P.separation / 2) 2 +
    P.coil.magneticFieldOnAxis 𝓕 (z - P.separation / 2) 2

private lemma hasDerivAt_offsetField (a z : ℝ) :
    HasDerivAt (fun x => P.coil.magneticFieldOnAxis 𝓕 (x + a) 2)
      (-3 * 𝓕.μ₀ * P.coil.current * P.coil.radius ^ 2 * (z + a) /
        (2 * √(P.coil.radius ^ 2 + (z + a) ^ 2) ^ 5)) z := by
  simp_rw [CircularCoil.magneticFieldOnAxis_eq, PiLp.single_eq_same]
  have hr := P.coil.radius_pos
  have hd := ((((hasDerivAt_id' z).add_const a).pow 2).const_add
    (P.coil.radius ^ 2)).sqrt (by simp only [Pi.pow_apply]; positivity)
  refine ((hasDerivAt_const z (𝓕.μ₀ * P.coil.current * P.coil.radius ^ 2)).div
    ((hd.pow 3).const_mul 2) (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

private lemma hasDerivAt_deriv_offsetField_zero (a : ℝ) :
    HasDerivAt (deriv (fun x => P.coil.magneticFieldOnAxis 𝓕 (x + a) 2))
      (3 * 𝓕.μ₀ * P.coil.current * P.coil.radius ^ 2 * (4 * a ^ 2 - P.coil.radius ^ 2) /
        (2 * √(P.coil.radius ^ 2 + a ^ 2) ^ 7)) 0 := by
  rw [funext fun z => (P.hasDerivAt_offsetField 𝓕 a z).deriv]
  have hr := P.coil.radius_pos
  have hx := (hasDerivAt_id' (0 : ℝ)).add_const a
  have hd := ((hx.pow 2).const_add (P.coil.radius ^ 2)).sqrt
    (by simp only [Pi.pow_apply, zero_add]; positivity)
  refine ((hx.const_mul (-3 * 𝓕.μ₀ * P.coil.current * P.coil.radius ^ 2)).div
    ((hd.pow 5).const_mul 2) (by simp only [Pi.pow_apply, zero_add]; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, zero_add]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-!

## B. The Helmholtz condition

-/

/-- Symmetry cancels the first derivative of the axial field at the midpoint. -/
lemma hasDerivAt_axialField_zero : HasDerivAt (P.axialField 𝓕) 0 0 := by
  refine ((P.hasDerivAt_offsetField 𝓕 (P.separation / 2) 0).add
    (P.hasDerivAt_offsetField 𝓕 (-(P.separation / 2)) 0)).congr_deriv ?_
  simp [neg_div]

/-- The second axial derivative at the midpoint contains the factor `d² - R²`, where
`d` is the separation of the loops and `R` their common radius. -/
lemma hasDerivAt_deriv_axialField_zero :
    HasDerivAt (deriv (P.axialField 𝓕))
      (3 * 𝓕.μ₀ * P.coil.current * P.coil.radius ^ 2 * (P.separation ^ 2 - P.coil.radius ^ 2) /
        √(P.coil.radius ^ 2 + (P.separation / 2) ^ 2) ^ 7) 0 := by
  have h : deriv (P.axialField 𝓕) =
      deriv (fun x => P.coil.magneticFieldOnAxis 𝓕 (x + P.separation / 2) 2) +
      deriv (fun x => P.coil.magneticFieldOnAxis 𝓕 (x - P.separation / 2) 2) := by
    funext z
    exact deriv_add (P.hasDerivAt_offsetField 𝓕 (P.separation / 2) z).differentiableAt
      (P.hasDerivAt_offsetField 𝓕 (-(P.separation / 2)) z).differentiableAt
  rw [h]
  refine ((P.hasDerivAt_deriv_offsetField_zero 𝓕 (P.separation / 2)).add
    (P.hasDerivAt_deriv_offsetField_zero 𝓕 (-(P.separation / 2)))).congr_deriv ?_
  rw [neg_sq]
  ring

/-- For nonzero current, the second derivative of the axial field vanishes at the midpoint
exactly at the Helmholtz spacing of one radius. -/
lemma deriv_deriv_axialField_zero_eq_zero_iff (hI : P.coil.current ≠ 0) :
    deriv (deriv (P.axialField 𝓕)) 0 = 0 ↔ P.separation = P.coil.radius := by
  have hr := P.coil.radius_pos
  have hd : 0 < √(P.coil.radius ^ 2 + (P.separation / 2) ^ 2) := by positivity
  rw [(P.hasDerivAt_deriv_axialField_zero 𝓕).deriv]
  simp [div_eq_zero_iff, hd.ne', hI, hr.ne', sub_eq_zero, sq_eq_sq₀ P.separation_pos.le hr.le]

end CoilPair
end Electromagnetism
