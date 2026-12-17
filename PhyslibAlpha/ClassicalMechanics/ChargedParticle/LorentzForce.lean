/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Basic
public import Physlib.SpaceAndTime.Space.CrossProduct
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
/-!

# The Lorentz force on a charged particle

The force of given electric and magnetic fields on a charged particle and its power.

## i. Overview

A particle of charge `q` at the position `x` with the velocity `v` experiences the force
`q (E(t, x) + v ⨯ B(t, x))` in an electric field `E` and a magnetic field `B`, in SI units. The
fields are prescribed. They need not satisfy Maxwell's equations, and the field that the particle
itself produces is not included.

The magnetic force is perpendicular to the velocity and does no work. The power delivered to the
particle is therefore the power `q ⟪E, v⟫` of the electric force, whatever the magnetic field is.

## ii. Key results

- `ChargedParticle.lorentzForce` : The Lorentz force.
- `ChargedParticle.inner_lorentzForce_velocity` : The power of the Lorentz force is that of the
  electric force.

## iii. Table of contents

- A. The Lorentz force
- B. The power of the Lorentz force

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 19](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=20),
  which is page 20 of the PDF, for the Lorentz force in SI units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (S : ChargedParticle) (E : ElectricField) (B : MagneticField) (t : Time) (x : Space)
  (v : EuclideanSpace ℝ (Fin 3))

/-!

## A. The Lorentz force

-/

/-- The Lorentz force `q (E(t, x) + v ⨯ B(t, x))`, in SI units, of the electric field `E` and the
magnetic field `B` at the time `t` on a particle of charge `q` at the position `x` with the
velocity `v`. -/
noncomputable def lorentzForce : EuclideanSpace ℝ (Fin 3) :=
  S.charge • (E t x + v ⨯ₑ₃ B t x)

/-- Reversal of the charge reverses the Lorentz force. -/
@[simp]
lemma lorentzForce_chargeConjugate :
    S.chargeConjugate.lorentzForce E B t x v = -S.lorentzForce E B t x v := by
  simp only [lorentzForce, chargeConjugate_charge, neg_smul]

/-- Reversal of both fields reverses the Lorentz force. -/
lemma lorentzForce_neg_neg : S.lorentzForce (-E) (-B) t x v = -S.lorentzForce E B t x v := by
  simp only [lorentzForce, Pi.neg_apply, ← smul_neg, neg_add]
  congr 2
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-!

## B. The power of the Lorentz force

-/

/-- The power of the Lorentz force on a particle of charge `q` with the velocity `v` is the power
`q ⟪E, v⟫` of the force of the electric field `E`, because the magnetic force is perpendicular to
the velocity. -/
lemma inner_lorentzForce_velocity :
    ⟪S.lorentzForce E B t x v, v⟫_ℝ = S.charge * ⟪E t x, v⟫_ℝ := by
  rw [lorentzForce, real_inner_smul_left, inner_add_left,
    real_inner_comm v (v ⨯ₑ₃ _), Space.inner_self_cross, add_zero]

end ChargedParticle

end ClassicalMechanics
