/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Lemma
/-!

# Charged particles

The mass and the charge of a charged particle.

## i. Overview

A charged particle is specified here by its mass and its charge. The charge carries its sign, so
that an electron has negative charge. A vanishing charge is allowed, since a neutral particle in
electric and magnetic fields is then the special case of free motion. Free motion in one dimension
is treated separately in `ClassicalMechanics.FreeParticle`.

The structure contains neither a position nor a velocity. The motion of the particle is a path in
space that satisfies the equation of motion in
`PhyslibAlpha.ClassicalMechanics.ChargedParticle.EquationOfMotion`. The same particle can
therefore be considered on different trajectories and in different fields. This differs from
`ClassicalMechanics.ReferenceFrame.Particle`, which has a mass and a position as a function of
time, but no charge.

Mass and charge are real numbers in a coherent system of units.

## ii. Key results

- `ChargedParticle` : A particle, given by its mass and its charge.
- `ChargedParticle.chargeConjugate` : The particle with the same mass and the opposite charge.

## iii. Table of contents

- A. The input data
- B. Reversal of the charge

## iv. References

* None.
-/

@[expose] public section

namespace ClassicalMechanics

/-!

## A. The input data

-/

/-- A charged particle, given by its mass and its signed charge in a coherent system of units. The
charge may be zero. -/
@[ext]
structure ChargedParticle where
  /-- The mass of the particle, which is the rest mass if the motion is relativistic. -/
  mass : ℝ
  /-- The charge of the particle, including its sign. -/
  charge : ℝ
  /-- The mass of the particle is positive. -/
  mass_pos : 0 < mass

namespace ChargedParticle

variable (S : ChargedParticle)

/-- The mass of the particle is not zero. -/
@[simp]
lemma mass_ne_zero : S.mass ≠ 0 := S.mass_pos.ne'

/-- The mass of the particle is not negative. -/
@[simp]
lemma mass_nonneg : 0 ≤ S.mass := S.mass_pos.le

/-!

## B. Reversal of the charge

-/

/-- The charge conjugate, the particle with the same mass and the opposite charge. For the electron
this has the mass and the charge of the positron. -/
def chargeConjugate : ChargedParticle where
  mass := S.mass
  charge := -S.charge
  mass_pos := S.mass_pos

/-- Reversal of the charge does not change the mass. -/
@[simp]
lemma chargeConjugate_mass : S.chargeConjugate.mass = S.mass := rfl

/-- Reversal of the charge changes the sign of the charge. -/
@[simp]
lemma chargeConjugate_charge : S.chargeConjugate.charge = -S.charge := rfl

/-- Reversal of the charge twice gives the original particle. -/
@[simp]
lemma chargeConjugate_chargeConjugate : S.chargeConjugate.chargeConjugate = S := by
  ext <;> simp

end ChargedParticle

end ClassicalMechanics
