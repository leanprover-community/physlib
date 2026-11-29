/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# The instantaneous virial identity

The derivatives of the scalar virial and the mass-weighted squared radius of a Newtonian system.

## i. Overview

For each particle, pair its position with its momentum and sum to obtain the scalar virial
`G`. Newton's second law gives `G' = 2 T + W`, where `T` is total kinetic energy and `W`
is the sum of positions paired with net forces. The mass-weighted squared radius `I` has
derivative `2 G`, so `I'' = 4 T + 2 W`.
These instantaneous identities hold for finite Newtonian systems in any spatial dimension.
A time-averaged virial theorem requires further conditions on the boundary term.

## ii. Key results

- `Particle.hasDerivAt_virial` gives the single-particle identity.
- `hasDerivAt_virial` gives the derivative of the total scalar virial.
- `hasDerivAt_momentOfInertia` gives the derivative of the mass-weighted squared radius.
- `deriv_deriv_momentOfInertia` gives the Lagrange-Jacobi identity.

## iii. Table of contents

- A. Single-particle virial identities
- B. Total virial and mass-weighted squared radius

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

/-- The mass-weighted squared distance of a particle from its frame's origin. -/
def Particle.momentOfInertia {S : NewtonianSystem d} (p : S.Particle) (t : ℝ) : ℝ :=
  p.mass.val * ‖p.pos t‖ ^ 2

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

/-- The mass-weighted squared distance changes at twice the scalar virial. -/
lemma Particle.hasDerivAt_momentOfInertia {S : NewtonianSystem d} (p : S.Particle) (t : ℝ) :
    HasDerivAt p.momentOfInertia (2 * p.virial t) t := by
  have hp : HasDerivAt p.pos (p.velocity t) t :=
    (p.1.pos_twice_differentiable.1 t).hasDerivAt
  have hmom : p.momentum t = p.mass.val • p.velocity t := rfl
  convert hp.norm_sq.const_mul p.mass.val using 1
  · rfl
  · simp only [Particle.virial, hmom, real_inner_smul_right]
    ring

/-!
## B. Total virial and mass-weighted squared radius
-/

variable (S : NewtonianSystem d)

/-- The total mass-weighted squared distance to the inertial frame's origin. -/
def momentOfInertia (t : ℝ) : ℝ :=
  ∑ p : S.Particle, p.momentOfInertia t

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

/-- The total mass-weighted squared radius changes at twice the scalar virial. -/
lemma hasDerivAt_momentOfInertia (t : ℝ) :
    HasDerivAt S.momentOfInertia (2 * S.virial t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun p (_ : p ∈ (Finset.univ : Finset S.Particle)) => p.hasDerivAt_momentOfInertia t)
  simpa only [momentOfInertia, virial, ← Finset.mul_sum] using! hsum

/-- The derivative of the mass-weighted squared radius has derivative `4 T + 2 W`. -/
lemma hasDerivAt_deriv_momentOfInertia (t : ℝ) :
    HasDerivAt (deriv S.momentOfInertia)
      (4 * S.kineticEnergy t + 2 * S.forceVirial t) t := by
  have hderiv : deriv S.momentOfInertia = fun s => 2 * S.virial s :=
    funext fun s => (S.hasDerivAt_momentOfInertia s).deriv
  rw [hderiv]
  convert (S.hasDerivAt_virial t).const_mul 2 using 1
  ring

/-- The Lagrange-Jacobi identity for a finite Newtonian particle system. -/
lemma deriv_deriv_momentOfInertia (t : ℝ) :
    deriv (deriv S.momentOfInertia) t = 4 * S.kineticEnergy t + 2 * S.forceVirial t :=
  (S.hasDerivAt_deriv_momentOfInertia t).deriv

end ClassicalMechanics.PointParticle.NewtonianSystem
