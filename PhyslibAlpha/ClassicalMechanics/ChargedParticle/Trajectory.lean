/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.EquationOfMotion
public import PhyslibAlpha.ClassicalMechanics.NewtonianTrajectory.Basic
/-!

# The motion of a charged particle in a general force field

The equation of motion of a charged particle as Newton's second law in a force field.

## i. Overview

The equation of motion `ChargedParticle.IsSolution` concerns the Lorentz force of an electric and
a magnetic field. Some results need a more general force, for example a uniform force such as
gravity added to the magnetic force. For these the path of the particle is a
`ClassicalMechanics.IsNewtonianTrajectory` with the mass of the particle. This module shows that
under the Lorentz force such a trajectory is the same as a solution of the equation of motion.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.isNewtonianTrajectory_lorentzForce_iff` : A Newtonian
  trajectory under the Lorentz force is a solution of the equation of motion.

## iii. Table of contents

- A. The Lorentz force

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  equations (3.1.1) and (3.1.2) on page 23, for the motion in a magnetic field.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle

variable {S : ChargedParticle} {x : Time → Space} {E : ElectricField} {B : MagneticField}

/-!

## A. The Lorentz force

-/

/-- Along a solution of the equation of motion the product of the mass and the acceleration is the
Lorentz force. -/
lemma IsSolution.mass_smul_deriv_derivVec (h : S.IsSolution E B x) (t : Time) :
    S.mass • ∂ₜ (∂ₜᵥ x) t = S.lorentzForce E B t (x t) (∂ₜᵥ x t) := by
  rw [← h.equationOfMotion, S.deriv_momentum h.differentiable_velocity]

/-- A path is a Newtonian trajectory of a particle with the mass of `S` under the Lorentz force if
and only if it is a solution of the equation of motion. -/
lemma isNewtonianTrajectory_lorentzForce_iff :
    IsNewtonianTrajectory S.mass (S.lorentzForce E B) x ↔ S.IsSolution E B x :=
  ⟨fun h => ⟨h.differentiable_position, h.differentiable_velocity, fun t => by
      rw [S.deriv_momentum h.differentiable_velocity, h.newton_second_law]⟩,
    fun h => ⟨h.differentiable_position, h.differentiable_velocity, h.mass_smul_deriv_derivVec⟩⟩

/-- A solution of the equation of motion is a Newtonian trajectory under the Lorentz force. -/
lemma IsSolution.isNewtonianTrajectory (h : S.IsSolution E B x) :
    IsNewtonianTrajectory S.mass (S.lorentzForce E B) x :=
  isNewtonianTrajectory_lorentzForce_iff.mpr h

end ChargedParticle

end ClassicalMechanics
