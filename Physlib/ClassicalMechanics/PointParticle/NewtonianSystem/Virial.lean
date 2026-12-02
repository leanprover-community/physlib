/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.KineticEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# The instantaneous virial identity

The time derivative of the scalar virial of a Newtonian system.

## i. Overview

For each particle, pair its position with its momentum and sum to obtain the scalar virial
`G`. Newton's second law gives `G' = 2 T + W`, where `T` is total kinetic energy and `W`
is the sum of positions paired with net forces.
These instantaneous identities hold for finite Newtonian systems in any spatial dimension.
A time-averaged virial theorem requires further conditions on the boundary term.

## ii. Key results

- `Particle.hasDerivAt_virial` gives the single-particle identity.
- `hasDerivAt_virial` gives the derivative of the total scalar virial.

## iii. Table of contents

- A. Single-particle virial identities
- B. Total virial

## iv. References

* See the Newtonian-system API map.
-/

@[expose] public noncomputable section

open scoped Classical BigOperators InnerProductSpace

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame

variable {d : ℕ}

/-!
## A. Single-particle virial identities
-/

/-- The scalar virial of a particle about its frame's origin. -/
def Particle.virial {S : NewtonianSystem d} (p : S.Particle) (t : ℝ) : ℝ :=
  ⟪p.pos t, p.momentum t⟫_ℝ

/-- The scalar virial changes at twice the kinetic energy plus position paired with net force. -/
lemma Particle.hasDerivAt_virial {S : NewtonianSystem d} (p : S.Particle) (t : ℝ) :
    HasDerivAt p.virial
      (2 * p.kineticEnergy t + ⟪p.pos t, netForce p S.internalForces S.externalForces t⟫_ℝ) t := by
  have hp : HasDerivAt p.pos (p.velocity t) t :=
    (p.1.pos_twice_differentiable.1 t).hasDerivAt
  have hv : HasDerivAt p.velocity (p.acceleration t) t :=
    (p.1.pos_twice_differentiable.2 t).hasDerivAt
  have hm : HasDerivAt p.momentum (p.mass.val • p.acceleration t) t :=
    hv.const_smul p.mass.val
  have hforce : netForce p S.internalForces S.externalForces t =
      p.mass.val • p.acceleration t :=
    congrFun (S.newton_second_law p) t
  have hmom : p.momentum t = p.mass.val • p.velocity t := rfl
  convert HasDerivAt.inner ℝ hp hm using 1
  · rfl
  · rw [hforce, hmom]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, Particle.kineticEnergy]
    ring

/-!
## B. Total virial
-/

variable (S : NewtonianSystem d)

/-- The sum of the scalar virials of the particles. -/
def virial (t : ℝ) : ℝ :=
  ∑ p : S.Particle, p.virial t

/-- The sum of particle positions paired with the net forces acting on them. -/
def forceVirial (t : ℝ) : ℝ :=
  ∑ p : S.Particle, ⟪p.pos t, netForce p S.internalForces S.externalForces t⟫_ℝ

/-- The total scalar virial changes at twice the kinetic energy plus the force virial. -/
lemma hasDerivAt_virial (t : ℝ) :
    HasDerivAt S.virial (2 * S.kineticEnergy t + S.forceVirial t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun p (_ : p ∈ (Finset.univ : Finset S.Particle)) => p.hasDerivAt_virial t)
  simpa only [virial, Finset.sum_add_distrib, ← Finset.mul_sum,
    kineticEnergy, forceVirial] using! hsum

end ClassicalMechanics.PointParticle.NewtonianSystem
