/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
public import Physlib.SpaceAndTime.Space.Module
/-!

# Newtonian trajectories in a force field

The motion of a particle of mass `m` under a force that depends on time, position and velocity.

## i. Overview

A particle of mass `m` moves in a force field `F(t, x, v)` when its path `x` satisfies Newton's
second law `m dv/dt = F(t, x, v)` with the velocity `v = dx/dt`. The force may depend on the
velocity, as the Lorentz force and friction do. Only the mass of the particle enters, so the same
definition serves charged particles, neutral molecules and stars. The force field is a given
function, and the definition does not ask how it arises. Under gravity the force is proportional to
the mass.

The point-particle systems `ClassicalMechanics.PointParticle.NewtonianSystem` describe given
motions of particles in a reference frame, with forces that are given functions of time. A force
field instead gives the force at every time, position and velocity, so that it determines the motion
of every particle from its initial position and velocity. The trajectories of all particles of one
mass in a force field are the characteristics of the kinetic equation of kinetic theory. The
conservative systems `ClassicalMechanics.NewtonianSystem` have the force `-∇V(x)` of a potential
`V`, which depends on the position only. Here the force may also depend on time and velocity.

The rate of change of the kinetic energy `m |v|² / 2` along a trajectory is the power `F ⬝ v`
delivered by the force.

## ii. Key results

- `ClassicalMechanics.IsNewtonianTrajectory` : Newton's second law in a force field.
- `ClassicalMechanics.IsNewtonianTrajectory.deriv_kineticEnergy` : The rate of change of the
  kinetic energy is the power delivered by the force.

## iii. Table of contents

- A. Newton's second law in a force field
- B. The kinetic energy

## iv. References

* L. D. Landau and E. M. Lifshitz, Mechanics, third edition, section 5, for Newton's equations.
  [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace

/-!

## A. Newton's second law in a force field

-/

/-- The path `x` is a trajectory of a particle of mass `m` in the force field `F t x v`, which may
depend on time, position and velocity. The path satisfies Newton's second law `m dv/dt = F`. The
position and the velocity are required to be differentiable. Without this condition a path that is
not differentiable could satisfy the equation, because Mathlib gives its derivative the value
zero. -/
structure IsNewtonianTrajectory (m : ℝ)
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Time → Space) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ x
  /-- The velocity is a differentiable function of time. -/
  differentiable_velocity : Differentiable ℝ (∂ₜᵥ x)
  /-- The product of the mass and the acceleration is the force. -/
  newton_second_law : ∀ t, m • ∂ₜ (∂ₜᵥ x) t = F t (x t) (∂ₜᵥ x t)

namespace IsNewtonianTrajectory

variable {m : ℝ} {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {x : Time → Space}

/-!

## B. The kinetic energy

-/

/-- The kinetic energy `m |v|² / 2` is a differentiable function of time along a trajectory. -/
lemma differentiable_kineticEnergy (h : IsNewtonianTrajectory m F x) :
    Differentiable ℝ fun t => 1 / 2 * m * ‖∂ₜᵥ x t‖ ^ 2 :=
  (h.differentiable_velocity.norm_sq ℝ).const_mul _

/-- The rate of change of the kinetic energy `m |v|² / 2` along a trajectory is the power `F ⬝ v`
delivered by the force. -/
lemma deriv_kineticEnergy (h : IsNewtonianTrajectory m F x) (t : Time) :
    ∂ₜ (fun t => 1 / 2 * m * ‖∂ₜᵥ x t‖ ^ 2) t = ⟪F t (x t) (∂ₜᵥ x t), ∂ₜᵥ x t⟫_ℝ := by
  have hv := h.differentiable_velocity
  simp only [← real_inner_self_eq_norm_sq, mul_comm (1 / 2 * m)]
  rw [Time.deriv_mul_const _ _ (hv.inner ℝ hv t), Time.deriv_inner (hv t) (hv t),
    ← h.newton_second_law, real_inner_smul_left, real_inner_comm (∂ₜ (∂ₜᵥ x) t)]
  ring

end IsNewtonianTrajectory

end ClassicalMechanics
