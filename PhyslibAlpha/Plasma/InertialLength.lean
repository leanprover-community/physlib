/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Plasma.DebyeLength
public import Physlib.Units.WithDim.Basic
/-!

# The inertial length

The distance over which the charged particles of a plasma screen an electromagnetic field.

## i. Overview

In a plasma without collisions and without a background magnetic field, an electromagnetic field
of a frequency well below the plasma frequency `ω_p` penetrates to a depth of the order of the
inertial length or skin depth `c / ω_p`. Its square is `m / (μ₀ n q²)`. The ratio of the Debye
length to the inertial length is the ratio of the root mean square `√(k_B T / m)` of one velocity
component to the speed of light. This module defines the length and does not derive the
penetration of the field.

## ii. Key results

- `PlasmaSpecies.inertialLength` : The inertial length `c / ω_p`.
- `PlasmaSpecies.inertialLength_sq` : Its square is `m / (μ₀ n q²)`.
- `PlasmaSpecies.debyeLength_div_inertialLength` : The ratio of the Debye length to the inertial
  length.

## iii. Table of contents

- A. The inertial length
- B. The relation to the Debye length
- C. Dimensional correctness

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 28, for the inertial
  length in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace PlasmaSpecies

open Electromagnetism KineticTheory

variable (S : PlasmaSpecies) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The inertial length

-/

/-- The inertial length or skin depth `c / ω_p` of a species, where `ω_p` is its plasma
frequency. -/
noncomputable def inertialLength : ℝ := 𝓕.c / S.plasmaFrequency 𝓕

/-- The square of the inertial length is proportional to the mass of the particles, and inversely
proportional to their number density and squared charge. -/
lemma inertialLength_sq :
    S.inertialLength 𝓕 ^ 2 = S.mass / (𝓕.μ₀ * (S.numberDensity * S.charge ^ 2)) := by
  rw [inertialLength, div_pow, plasmaFrequency_sq, FreeSpace.c_sq, one_div,
    div_div_eq_mul_div, inv_mul_eq_div, mul_div_mul_left _ _ 𝓕.ε₀_ne_zero, div_div]

/-- The inertial length is positive. -/
lemma inertialLength_pos : 0 < S.inertialLength 𝓕 :=
  div_pos 𝓕.c.val_pos (S.plasmaFrequency_pos 𝓕)

/-- The inertial length does not depend on the sign of the charge. -/
@[simp]
lemma inertialLength_chargeConjugate :
    S.chargeConjugate.inertialLength 𝓕 = S.inertialLength 𝓕 := by
  simp [inertialLength]

/-!

## B. The relation to the Debye length

-/

/-- The ratio of the Debye length to the inertial length is the root mean square of one component of
the thermal velocity, divided by the speed of light. -/
lemma debyeLength_div_inertialLength :
    S.debyeLength 𝓕 kB T / S.inertialLength 𝓕 =
      rmsVelocityComponent S.mass kB T / 𝓕.c := by
  rw [inertialLength, div_div_eq_mul_div, debyeLength_mul_plasmaFrequency]

/-!

## C. Dimensional correctness

-/

open Dimension WithDim

/-- The relation `d = c / ω_p` between the inertial length `d`, the speed of light and the plasma
frequency, for quantities that carry their dimensions. -/
def InertialLengthEq (d : WithDim L𝓭 ℝ) (c : WithDim (L𝓭 * T𝓭⁻¹) ℝ) (ω : WithDim T𝓭⁻¹ ℝ) : Prop :=
  d = cast (c / ω)

/-- The formula for the inertial length is dimensionally correct. -/
lemma inertialLengthEq_isDimensionallyCorrect : IsDimensionallyCorrect InertialLengthEq := by
  simp [funext_iff, InertialLengthEq]

end PlasmaSpecies
