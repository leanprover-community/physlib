/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# The gyrofrequency of a charged particle

The frequency, the period and the radius of the gyration in a magnetic field.

## i. Overview

A particle of charge `q` and mass `m` in a uniform magnetic field moves on a circle about a line
parallel to the field, if it has no velocity along the field. Let `B` be the component of the field
along a fixed direction parallel to it, which may be negative. The gyrofrequency is `Ω = q B / m` in
SI units. It is also called the cyclotron frequency, and it carries the sign of `q B`. Many texts
use its absolute value.

The velocity rotates through the angle `-Ω t` about the fixed direction. Positive particles
therefore rotate clockwise when the field points towards the observer. This module defines the
quantities and proves their algebraic properties. It does not solve the equation of motion; the
rotation of the velocity is stated here as the motivation for the definitions.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.gyrofrequency` : The signed gyrofrequency `q B / m`.
- `ClassicalMechanics.ChargedParticle.gyroperiod` : The period `2 π / |Ω|`.
- `ClassicalMechanics.ChargedParticle.gyrofrequency_mul_gyroperiod` : The phase advances by `± 2 π`
  in one period.
- `ClassicalMechanics.ChargedParticle.gyroradius` : The radius `v / |Ω|` of the orbit at
  perpendicular speed `v`.

## iii. Table of contents

- A. The gyrofrequency
- B. The gyroperiod
- C. The gyroradius

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 2.4,
  equation (2.4.3) on page 12, for the signed frequency, and section 3.1, equations (3.1.4) and
  (3.1.5) on page 23, for the radius and the frequency. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 28](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=29),
  which is page 29 of the PDF, for the gyrofrequency and the gyroradius in Gaussian units.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics

namespace ChargedParticle

variable (s : ChargedParticle)

/-!

## A. The gyrofrequency

-/

/-- The gyrofrequency or cyclotron frequency `q B / m` of the particle `s` in a magnetic field with
the component `B` along a fixed direction. It has the sign of the charge when `B` is positive. -/
noncomputable def gyrofrequency (B : ℝ) : ℝ := s.charge * B / s.mass

/-- The gyrofrequency is `q B / m`. -/
lemma gyrofrequency_eq (B : ℝ) : s.gyrofrequency B = s.charge * B / s.mass := rfl

/-- The gyrofrequency vanishes without a magnetic field. -/
@[simp]
lemma gyrofrequency_zero : s.gyrofrequency 0 = 0 := by simp [gyrofrequency]

/-- The gyrofrequency changes sign with the magnetic field. -/
@[simp]
lemma gyrofrequency_neg (B : ℝ) : s.gyrofrequency (-B) = -s.gyrofrequency B := by
  simp [gyrofrequency, neg_div]

/-- The gyrofrequency changes sign with the charge. -/
@[simp]
lemma gyrofrequency_chargeConjugate (B : ℝ) :
    s.chargeConjugate.gyrofrequency B = -s.gyrofrequency B := by
  simp [gyrofrequency, neg_div]

/-- A charged particle in a nonzero magnetic field has a nonzero gyrofrequency. -/
lemma gyrofrequency_ne_zero {B : ℝ} (hq : s.charge ≠ 0) (hB : B ≠ 0) :
    s.gyrofrequency B ≠ 0 :=
  div_ne_zero (mul_ne_zero hq hB) s.mass_ne_zero

/-- The gyrofrequency of a positive charge is positive if the field component `B` is positive. -/
lemma gyrofrequency_pos {B : ℝ} (hq : 0 < s.charge) (hB : 0 < B) : 0 < s.gyrofrequency B :=
  div_pos (mul_pos hq hB) s.mass_pos

/-- The gyrofrequency of a negative charge is negative if the field component `B` is positive. -/
lemma gyrofrequency_neg_of_charge_neg {B : ℝ} (hq : s.charge < 0) (hB : 0 < B) :
    s.gyrofrequency B < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq hB) s.mass_pos

/-- The product of mass and gyrofrequency is `q B`. -/
lemma mass_mul_gyrofrequency (B : ℝ) : s.mass * s.gyrofrequency B = s.charge * B := by
  rw [gyrofrequency_eq, mul_div_cancel₀ _ s.mass_ne_zero]

/-!

## B. The gyroperiod

-/

/-- The gyroperiod `2 π / |Ω|`, where `Ω = q B / m` is the gyrofrequency. If the charge or the field
is zero there is no rotation, and the value is zero by convention. -/
noncomputable def gyroperiod (B : ℝ) : ℝ := 2 * Real.pi / |s.gyrofrequency B|

/-- The gyroperiod is `2 π / |Ω|`. -/
lemma gyroperiod_eq (B : ℝ) : s.gyroperiod B = 2 * Real.pi / |s.gyrofrequency B| := rfl

/-- The gyroperiod of a charged particle in a nonzero magnetic field is positive. -/
lemma gyroperiod_pos {B : ℝ} (hq : s.charge ≠ 0) (hB : B ≠ 0) : 0 < s.gyroperiod B :=
  div_pos (by positivity) (abs_pos.mpr (s.gyrofrequency_ne_zero hq hB))

/-- In one gyroperiod the phase `Ω t` advances by `2 π` or `-2 π`, depending on the sign of `q B`.
-/
lemma gyrofrequency_mul_gyroperiod {B : ℝ} (hq : s.charge ≠ 0) (hB : B ≠ 0) :
    s.gyrofrequency B * s.gyroperiod B = 2 * Real.pi ∨
      s.gyrofrequency B * s.gyroperiod B = -(2 * Real.pi) := by
  have hΩ := s.gyrofrequency_ne_zero hq hB
  rw [gyroperiod_eq]
  rcases abs_choice (s.gyrofrequency B) with h | h
  · left
    rw [h]
    field_simp
  · right
    rw [h]
    field_simp

/-!

## C. The gyroradius

-/

/-- The gyroradius or Larmor radius `v / |Ω|` of a particle with speed `v` perpendicular to the
magnetic field, where `Ω = q B / m` is the gyrofrequency. If the charge or the field is zero the
orbit is a straight line, and the value is zero by convention. -/
noncomputable def gyroradius (B v : ℝ) : ℝ := v / |s.gyrofrequency B|

/-- The gyroradius is not negative. -/
lemma gyroradius_nonneg (B : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ s.gyroradius B v :=
  div_nonneg hv (abs_nonneg _)

/-- The gyroradius is `m v / (|q| |B|)`. -/
lemma gyroradius_eq_mass_mul_div (B v : ℝ) :
    s.gyroradius B v = s.mass * v / (|s.charge| * |B|) := by
  rw [gyroradius, gyrofrequency_eq, abs_div, abs_mul, abs_of_pos s.mass_pos, div_div_eq_mul_div,
    mul_comm v]

end ChargedParticle

end ClassicalMechanics
