/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.KineticEnergy
public import PhyslibAlpha.ClassicalMechanics.PointParticle.OfPath
/-!

# A charged particle as a Newtonian system

The motion of a charged particle in electric and magnetic fields as a Newtonian system.

## i. Overview

The equation of motion of a charged particle gives the force as a law, a function of the time, the
position and the velocity. A solution `ClassicalMechanics.ChargedParticle.IsSolution` is a path in
space. It determines a `ClassicalMechanics.PointParticle.NewtonianSystem` with one particle in the
laboratory frame, on which the Lorentz force along the path acts as an external force.

The momentum and the kinetic energy of this system are those of the charged particle, and the power
is that of the electric field. The work-energy theorem for Newtonian systems then gives the change
in the kinetic energy of the particle over an interval of time.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsSolution.newtonianSystem` : A solution as a Newtonian
  system.
- `ClassicalMechanics.ChargedParticle.IsSolution.momentum_newtonianSystem`,
  `ClassicalMechanics.ChargedParticle.IsSolution.kineticEnergy_newtonianSystem`,
  `ClassicalMechanics.ChargedParticle.IsSolution.totalPower_newtonianSystem` : Its momentum, kinetic
  energy and power.
- `ClassicalMechanics.ChargedParticle.IsSolution.kineticEnergy_sub_eq_integral` : The change in the
  kinetic energy is the work of the electric field.

## iii. Table of contents

- A. The Newtonian system
- B. The work of the electric field

## iv. References

* H. Goldstein, C. Poole and J. Safko, Classical Mechanics. [ref: goldstein_classicalmechanics],
  Chapter 1.
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle.IsSolution

open Time Electromagnetism ReferenceFrame PointParticle InnerProductSpace

variable {S : ChargedParticle} {E : ElectricField} {B : MagneticField} {x : Time → Space}

/-!

## A. The Newtonian system

-/

/-- The Newtonian system of a charged particle on a solution of its equation of motion. The Lorentz
force is an external force and there are no internal forces. -/
noncomputable def newtonianSystem (h : S.IsSolution E B x) : NewtonianSystem 3 :=
  .ofPath (m := ⟨S.mass, S.mass_pos⟩) (F := fun t => S.lorentzForce E B t (x t) (∂ₜᵥ x t))
    h.differentiable_position h.differentiable_velocity
    fun t => by rw [h.acceleration_eq, smul_inv_smul₀ S.mass_ne_zero]

/-- The net external force on the system is the Lorentz force. -/
@[simp]
lemma netExternalForce_newtonianSystem (h : S.IsSolution E B x) (t : ℝ) :
    h.newtonianSystem.netExternalForce t =
      toLaboratory (S.lorentzForce E B ⟨t⟩ (x ⟨t⟩) (∂ₜᵥ x ⟨t⟩)) :=
  NewtonianSystem.netExternalForce_ofPath _ _ _ t

/-- The momentum of the system is that of the charged particle. -/
@[simp]
lemma momentum_newtonianSystem (h : S.IsSolution E B x) (t : ℝ) :
    h.newtonianSystem.momentum t = toLaboratory (S.momentum (∂ₜᵥ x ⟨t⟩)) :=
  NewtonianSystem.momentum_ofPath _ _ _ t

/-- The kinetic energy of the system is that of the charged particle. -/
@[simp]
lemma kineticEnergy_newtonianSystem (h : S.IsSolution E B x) (t : ℝ) :
    h.newtonianSystem.kineticEnergy t = S.kineticEnergy (∂ₜᵥ x ⟨t⟩) := by
  rw [newtonianSystem, NewtonianSystem.kineticEnergy_ofPath, ChargedParticle.kineticEnergy]
  ring

/-- The power delivered to the system is the power of the electric field alone, since the magnetic
force is perpendicular to the velocity. -/
@[simp]
lemma totalPower_newtonianSystem (h : S.IsSolution E B x) (t : ℝ) :
    h.newtonianSystem.totalPower t = S.charge * ⟪E ⟨t⟩ (x ⟨t⟩), ∂ₜᵥ x ⟨t⟩⟫_ℝ := by
  rw [newtonianSystem, NewtonianSystem.totalPower_ofPath, real_inner_comm,
    inner_lorentzForce_velocity]

/-!

## B. The work of the electric field

-/

/-- The change in the kinetic energy of a charged particle over an interval of time is the work of
the electric field along its path. -/
lemma kineticEnergy_sub_eq_integral (h : S.IsSolution E B x) (a b : ℝ)
    (hi : IntervalIntegrable (fun t : ℝ => S.charge * ⟪E ⟨t⟩ (x ⟨t⟩), ∂ₜᵥ x ⟨t⟩⟫_ℝ)
      MeasureTheory.volume a b) :
    S.kineticEnergy (∂ₜᵥ x ⟨b⟩) - S.kineticEnergy (∂ₜᵥ x ⟨a⟩) =
      ∫ t in a..b, S.charge * ⟪E ⟨t⟩ (x ⟨t⟩), ∂ₜᵥ x ⟨t⟩⟫_ℝ := by
  have h1 := h.newtonianSystem.kineticEnergy_sub_eq_integral_totalPower a b
    (by rwa [funext h.totalPower_newtonianSystem])
  simpa only [kineticEnergy_newtonianSystem, totalPower_newtonianSystem] using h1

end ClassicalMechanics.ChargedParticle.IsSolution
