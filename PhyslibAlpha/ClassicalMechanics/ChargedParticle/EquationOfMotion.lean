/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.LorentzForce
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Momentum
/-!

# The equation of motion of a charged particle

Newton's second law for a charged particle in given electric and magnetic fields.

## i. Overview

A particle of mass `m` and charge `q` moves in an electric field `E` and a magnetic field `B`
according to Newton's second law with the Lorentz force,
`dp/dt = q (E(t, x) + v ⨯ B(t, x))`, in SI units, where `x` is the position, `v = dx/dt` the
velocity and `p = m v` the momentum. The motion is taken to be nonrelativistic, and the loss of
energy by radiation is neglected. For relativistic motion the law has the same form with another
momentum.

The fields may depend on time and position. The equation of motion is a condition on a path in
space. A solution is a path that satisfies it and whose position and velocity are differentiable.
The existence of solutions is not part of this module.

In `ClassicalMechanics.PointParticle.NewtonianSystem` the forces are recorded by their values along
the motion, as functions of time in the coordinates of a reference frame. Here the force is given
as a law, a function of the time, the position and the velocity, and the motion is a path in
`Space`. A solution of the equation of motion determines a Newtonian system with one particle and
one external force. This system is `ChargedParticle.IsSolution.newtonianSystem`.

Reversal of the charge has the same effect as reversal of both fields. A particle and its charge
conjugate therefore have the same trajectories in opposite fields.

## ii. Key results

- `ChargedParticle.EquationOfMotion` : Newton's second law with the Lorentz force.
- `ChargedParticle.IsSolution` : A solution of the equation of motion.
- `ChargedParticle.IsSolution.acceleration_eq` : The acceleration of the particle.
- `ChargedParticle.isSolution_chargeConjugate_iff` : Reversal of the charge and the fields.

## iii. Table of contents

- A. The equation of motion
- B. Solutions
- C. Reversal of the charge

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.6,
  equation (3.6.1) on page 47. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Electromagnetism

namespace ChargedParticle

/-!

## A. The equation of motion

-/

/-- The path `x` satisfies the nonrelativistic equation of motion
`dp/dt = q (E(t, x) + v ⨯ B(t, x))`, in SI units, of a particle of mass `m` and charge `q` in the
electric field `E` and the magnetic field `B`, where `v = dx/dt` is the velocity and `p = m v` the
momentum. The velocity is the derivative `∂ₜᵥ x` of a path of points, which is a vector. -/
def EquationOfMotion (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (x : Time → Space) : Prop :=
  ∀ t, ∂ₜ (fun t => S.momentum (∂ₜᵥ x t)) t = S.lorentzForce E B t (x t) (∂ₜᵥ x t)

/-!

## B. Solutions

-/

/-- The path `x` is a solution of the equation of motion of a charged particle in the electric field
`E` and the magnetic field `B`. The position and the velocity are required to be differentiable.
Without this condition a path that is not differentiable could satisfy the equation, because Mathlib
gives its derivative the value zero. -/
@[mk_iff]
structure IsSolution (S : ChargedParticle) (E : ElectricField) (B : MagneticField)
    (x : Time → Space) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ x
  /-- The velocity is a differentiable function of time. -/
  differentiable_velocity : Differentiable ℝ (∂ₜᵥ x)
  /-- The path satisfies the equation of motion. -/
  equationOfMotion : S.EquationOfMotion E B x

/-- Along a solution of the equation of motion the acceleration is the Lorentz force divided by the
mass. -/
lemma IsSolution.acceleration_eq {S : ChargedParticle} {E : ElectricField} {B : MagneticField}
    {x : Time → Space} (h : S.IsSolution E B x) (t : Time) :
    ∂ₜ (∂ₜᵥ x) t = S.mass⁻¹ • S.lorentzForce E B t (x t) (∂ₜᵥ x t) := by
  rw [← h.equationOfMotion, S.deriv_momentum h.differentiable_velocity,
    inv_smul_smul₀ S.mass_ne_zero]

/-!

## C. Reversal of the charge

-/

/-- A path satisfies the equation of motion of the charge conjugate in the opposite electric and
magnetic fields if and only if it satisfies that of the particle in the original fields. -/
lemma equationOfMotion_chargeConjugate_iff {S : ChargedParticle} {E : ElectricField}
    {B : MagneticField} {x : Time → Space} :
    S.chargeConjugate.EquationOfMotion (-E) (-B) x ↔ S.EquationOfMotion E B x := by
  simp [EquationOfMotion, lorentzForce_neg_neg]

/-- The charge conjugate has the same trajectories in the opposite electric and magnetic fields as
the particle in the original fields. -/
lemma isSolution_chargeConjugate_iff {S : ChargedParticle} {E : ElectricField}
    {B : MagneticField} {x : Time → Space} :
    S.chargeConjugate.IsSolution (-E) (-B) x ↔ S.IsSolution E B x := by
  simp [isSolution_iff, equationOfMotion_chargeConjugate_iff]

end ChargedParticle

end ClassicalMechanics
