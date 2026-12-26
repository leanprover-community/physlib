/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
/-!

# Species of charged particles in a plasma

A species of charged particles with its number density.

## i. Overview

A plasma consists of several species of charged particles, such as the electrons and one or more
kinds of ions. A `PlasmaSpecies` is a `ClassicalMechanics.ChargedParticle`, which has a mass and a
charge, together with the number density of these particles. The charge is not zero and the density
is positive.

The density is that of a uniform plasma, or the local value at one time and position. For a species
with the velocity distribution `f` it is `KineticTheory.VelocityDistribution.density f`, which has a
meaning for every distribution. The temperature is not part of the structure, because in kinetic
theory a species need not be in thermal equilibrium. Quantities that refer to a temperature, such as
the Debye length, take it as a separate argument.

## ii. Key results

- `PlasmaSpecies` : A species of charged particles with its number density.
- `PlasmaSpecies.chargeConjugate` : The species with the opposite charge.

## iii. Table of contents

- A. The structure
- B. Reversal of the charge

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 2.3, equation (2.3.6) on page 11, for the density, charge and mass
  of a species. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

/-!

## A. The structure

-/

/-- A species of charged particles in a plasma, given by the mass and the charge of a particle and
the number density of the particles. -/
@[ext]
structure PlasmaSpecies extends ClassicalMechanics.ChargedParticle where
  /-- The number of particles per unit volume. -/
  numberDensity : ℝ
  /-- The particles are charged. -/
  charge_ne_zero : charge ≠ 0
  /-- The number density is positive. -/
  numberDensity_pos : 0 < numberDensity

namespace PlasmaSpecies

variable (S : PlasmaSpecies)

/-- The product of the number density and the squared charge of a species is positive. -/
lemma numberDensity_mul_charge_sq_pos : 0 < S.numberDensity * S.charge ^ 2 :=
  mul_pos S.numberDensity_pos (sq_pos_of_ne_zero S.charge_ne_zero)

/-!

## B. Reversal of the charge

-/

/-- The species of the same mass and number density with the opposite charge. -/
def chargeConjugate : PlasmaSpecies where
  toChargedParticle := S.toChargedParticle.chargeConjugate
  numberDensity := S.numberDensity
  charge_ne_zero := neg_ne_zero.mpr S.charge_ne_zero
  numberDensity_pos := S.numberDensity_pos

/-- Reversal of the charge acts on the particles of the species. -/
@[simp]
lemma chargeConjugate_toChargedParticle :
    S.chargeConjugate.toChargedParticle = S.toChargedParticle.chargeConjugate := rfl

/-- Reversal of the charge does not change the number density. -/
@[simp]
lemma chargeConjugate_numberDensity : S.chargeConjugate.numberDensity = S.numberDensity := rfl

end PlasmaSpecies
