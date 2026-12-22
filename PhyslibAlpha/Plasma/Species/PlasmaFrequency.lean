/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.Thermodynamics.Temperature.Basic
/-!

# The plasma frequency and the characteristic lengths of a plasma

The plasma frequency, the Debye length and the inertial length of a species.

## i. Overview

The electrons of a plasma that are displaced from a neutralizing background oscillate at the plasma
frequency `√(n q² / (ε₀ m))`. Together with the thermal speed and the speed of light this frequency
determines the Debye length, over which charges are screened, and the inertial length or skin
depth, over which electromagnetic fields are screened. This module defines these quantities for one
species of charge `q`, mass `m` and number density `n`, at the temperature `T`, and proves the
relations between them. The quantities are in SI units, with the permittivity `ε₀`, the
permeability `μ₀` and the speed of light `c` of the free space `𝓕`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.plasmaFrequency` : The plasma frequency.
- `ClassicalMechanics.ChargedParticle.debyeLength` : The Debye length.
- `ClassicalMechanics.ChargedParticle.inertialLength` : The inertial length `c / ω_p`.
- `ClassicalMechanics.ChargedParticle.debyeLength_mul_plasmaFrequency` : The product of the Debye
  length and the plasma frequency is the root mean square `√(k_B T / m)` of one velocity component.
- `ClassicalMechanics.ChargedParticle.inertialLength_sq` : The squared inertial length is
  `m / (μ₀ n q²)`.

## iii. Table of contents

- A. The plasma frequency
- B. The Debye length
- C. The inertial length

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Chapter 2: the Debye length in Section 2.2, equation (2.2.8) on page 7;
  the plasma frequency of a species in Section 2.3, equation (2.3.6) on page 11; and the relation
  `ω_p λ_D = C_s` with the thermal speed `C_s = √(k_B T / m)` of equation (2.1.3), equation (2.3.7)
  on page 11. [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 28, for the plasma
  frequency, the Debye length and the inertial length in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Electromagnetism

namespace ClassicalMechanics.ChargedParticle

variable (s : ChargedParticle) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature) {n : ℝ}

/-!

## A. The plasma frequency

-/

/-- The plasma frequency `√(n q² / (ε₀ m))` of a species of number density `n`. -/
noncomputable def plasmaFrequency (n : ℝ) : ℝ := √(n * s.charge ^ 2 / (𝓕.ε₀ * s.mass))

/-- The squared plasma frequency is `n q² / (ε₀ m)`. -/
lemma plasmaFrequency_sq (hn : 0 ≤ n) :
    s.plasmaFrequency 𝓕 n ^ 2 = n * s.charge ^ 2 / (𝓕.ε₀ * s.mass) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hn (sq_nonneg _))
    (mul_nonneg 𝓕.ε₀_nonneg s.mass_nonneg))

/-- The plasma frequency of a charged species of positive density is positive. -/
lemma plasmaFrequency_pos (hq : s.charge ≠ 0) (hn : 0 < n) : 0 < s.plasmaFrequency 𝓕 n :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hn (by positivity))
    (mul_pos 𝓕.ε₀_pos s.mass_pos))

/-- The plasma frequency does not depend on the sign of the charge. -/
@[simp]
lemma plasmaFrequency_chargeConjugate (n : ℝ) :
    plasmaFrequency s.chargeConjugate 𝓕 n = s.plasmaFrequency 𝓕 n := by
  simp [plasmaFrequency]

/-!

## B. The Debye length

-/

/-- The Debye length `√(ε₀ k_B T / (n q²))` of a species of number density `n` at
temperature `T`. -/
noncomputable def debyeLength (n : ℝ) : ℝ := √(𝓕.ε₀ * (kB * T) / (n * s.charge ^ 2))

/-- The Debye length times the plasma frequency is the root mean square `√(k_B T / m)` of one
component of the velocity. -/
lemma debyeLength_mul_plasmaFrequency (hq : s.charge ≠ 0) (hn : 0 < n) :
    s.debyeLength 𝓕 kB T n * s.plasmaFrequency 𝓕 n = √(kB * T / s.mass) := by
  have hT : 0 ≤ (kB : ℝ) * T := mul_nonneg kB.val_nonneg T.val.2
  have hε := 𝓕.ε₀_pos
  rw [debyeLength, plasmaFrequency, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [s.mass_ne_zero]

/-!

## C. The inertial length

-/

/-- The inertial length or skin depth `c / ω_p` of a species of number density `n`. -/
noncomputable def inertialLength (n : ℝ) : ℝ := 𝓕.c / s.plasmaFrequency 𝓕 n

/-- The squared inertial length is `m / (μ₀ n q²)`. -/
lemma inertialLength_sq (hn : 0 ≤ n) :
    s.inertialLength 𝓕 n ^ 2 = s.mass / (𝓕.μ₀ * (n * s.charge ^ 2)) := by
  rw [inertialLength, div_pow, plasmaFrequency_sq _ _ hn, FreeSpace.c_sq, one_div,
    div_div_eq_mul_div, inv_mul_eq_div, mul_div_mul_left _ _ 𝓕.ε₀_ne_zero, div_div]

end ClassicalMechanics.ChargedParticle
