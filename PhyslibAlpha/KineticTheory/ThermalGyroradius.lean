/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Gyrofrequency
public import PhyslibAlpha.KineticTheory.ThermalSpeed
/-!

# The thermal gyroradius

The gyroradius of a particle that moves across the magnetic field at the thermal speed.

## i. Overview

A charged particle with the speed `v⊥` across a uniform magnetic field `B` gyrates on a circle of
radius `v⊥ / |Ω|`, where `Ω = q B / m` is the gyrofrequency. At the thermal speed
`v_T = √(2 k_B T / m)` this is the thermal gyroradius `√(2 m k_B T) / |q B|`, the length scale of
the gyration of the particles of a species at the temperature `T`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.thermalGyroradius` : The gyroradius at the thermal speed.
- `ClassicalMechanics.ChargedParticle.thermalGyroradius_sq` : Its square is `2 m k_B T / (q B)²`.

## iii. Table of contents

- A. The thermal gyroradius

## iv. References

* R. Fitzpatrick, Plasma Physics: An Introduction, second edition, CRC Press, 2022, Section 1.3:
  the thermal speed `(2 T / m)^(1/2)` in energy units, equation (1.3) on page 4, and Section 1.8:
  the gyroradius `v_t / Ω` at the thermal speed, equations (1.29) and (1.30) on page 10.
  [ref: fitzpatrick_2022]
* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Section 3.1,
  equations (3.1.4) and (3.1.5) on page 23, for the gyroradius at a given perpendicular speed.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle KineticTheory

namespace ClassicalMechanics.ChargedParticle

variable (s : ChargedParticle) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The thermal gyroradius

-/

/-- The gyroradius of a particle whose perpendicular speed is the thermal speed. -/
noncomputable def thermalGyroradius (B : ℝ) : ℝ := s.gyroradius B (thermalSpeed s.mass kB T)

/-- The squared thermal gyroradius is `2 m k_B T / (q B)²`. -/
lemma thermalGyroradius_sq (B : ℝ) :
    s.thermalGyroradius kB T B ^ 2 = 2 * s.mass * (kB * T) / (s.charge * B) ^ 2 := by
  rw [thermalGyroradius, gyroradius, div_pow, sq_abs, thermalSpeed_sq s.mass_pos, gyrofrequency]
  field_simp [s.mass_ne_zero]

end ClassicalMechanics.ChargedParticle
