/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.EquationOfMotion
/-!

# The kinetic energy of a charged particle

The nonrelativistic kinetic energy and its rate of change in electric and magnetic fields.

## i. Overview

The nonrelativistic kinetic energy of a particle of mass `m` with velocity `v` is `m ‖v‖² / 2`. It
changes at the rate `⟪dp/dt, v⟫`, where `p = m v` is the momentum. Newton's second law
`dp/dt = q (E + v ⨯ B)` then gives the rate `q ⟪E, v⟫`, the power of the electric force, because the
magnetic force does no work.

Relativistic mechanics has another momentum and another kinetic energy as functions of the
velocity. The rate of change is again `⟪dp/dt, v⟫`, and the argument is then the same. Only the
nonrelativistic case is treated here.

## ii. Key results

- `ChargedParticle.kineticEnergy` : The kinetic energy.
- `ChargedParticle.deriv_kineticEnergy` : The rate of change of the kinetic energy is the scalar
  product `⟪dp/dt, v⟫`.
- `ChargedParticle.IsSolution.deriv_kineticEnergy` : Along a solution the rate of change is the
  power of the electric force.

## iii. Table of contents

- A. The kinetic energy
- B. The rate of change of the kinetic energy
- C. The rate of change along a solution

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  equation (3.1.2) on page 23, for the scalar product of the equation of motion with the velocity.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time InnerProductSpace Electromagnetism

namespace ChargedParticle

variable (S : ChargedParticle)

/-!

## A. The kinetic energy

-/

/-- The nonrelativistic kinetic energy `m ‖v‖² / 2` of a particle of mass `m` with the velocity
`v`. -/
noncomputable def kineticEnergy (v : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 / 2 * S.mass * ‖v‖ ^ 2

/-- The kinetic energy is not negative. -/
lemma kineticEnergy_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ S.kineticEnergy v := by
  simp [kineticEnergy, mul_nonneg]

/-- Two velocities give the same kinetic energy if and only if the speeds are equal. -/
lemma kineticEnergy_eq_iff (v w : EuclideanSpace ℝ (Fin 3)) :
    S.kineticEnergy v = S.kineticEnergy w ↔ ‖v‖ = ‖w‖ := by
  simp [kineticEnergy]

/-!

## B. The rate of change of the kinetic energy

-/

/-- The rate of change of the kinetic energy of a particle with the velocity `v(t)` is the scalar
product of the rate of change of the momentum with the velocity. -/
lemma deriv_kineticEnergy {v : Time → EuclideanSpace ℝ (Fin 3)} (hv : Differentiable ℝ v)
    (t : Time) : ∂ₜ (fun t => S.kineticEnergy (v t)) t =
      ⟪∂ₜ (fun t => S.momentum (v t)) t, v t⟫_ℝ := by
  rw [S.deriv_momentum hv]
  simp only [kineticEnergy, ← real_inner_self_eq_norm_sq, mul_comm (1 / 2 * S.mass)]
  rw [Time.deriv_mul_const _ _ (hv.inner ℝ hv t), Time.deriv_inner (hv t) (hv t),
    real_inner_smul_left, real_inner_comm (∂ₜ v t)]
  ring

/-!

## C. The rate of change along a solution

-/

variable {S} {E : ElectricField} {B : MagneticField} {x : Time → Space}

/-- The kinetic energy is a differentiable function of time along a solution of the equation of
motion. -/
lemma IsSolution.differentiable_kineticEnergy (h : S.IsSolution E B x) :
    Differentiable ℝ fun t => S.kineticEnergy (∂ₜᵥ x t) :=
  (h.differentiable_velocity.norm_sq ℝ).const_mul _

/-- Along a solution of the equation of motion in the electric field `E` and a magnetic field the
kinetic energy changes at the rate `q ⟪E, v⟫`, the power of the electric force on a particle of
charge `q` with the velocity `v`. -/
lemma IsSolution.deriv_kineticEnergy (h : S.IsSolution E B x) (t : Time) :
    ∂ₜ (fun t => S.kineticEnergy (∂ₜᵥ x t)) t = S.charge * ⟪E t (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [S.deriv_kineticEnergy h.differentiable_velocity, h.equationOfMotion,
    inner_lorentzForce_velocity]

end ChargedParticle

end ClassicalMechanics
