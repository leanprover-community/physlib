/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Virial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Moment of inertia about the origin

The mass-weighted squared radius of a Newtonian particle system.

## i. Overview

The scalar moment of inertia about the inertial frame's origin is the sum of the particle
masses times their squared distances from the origin. Its derivative is twice the scalar
virial. Differentiating once more gives the Lagrange-Jacobi identity.

## ii. Key results

- `hasDerivAt_momentOfInertia` gives the first derivative.
- `deriv_deriv_momentOfInertia` gives the second derivative in terms of kinetic energy and
  the force virial.

## iii. Table of contents

- A. Particle moment of inertia
- B. System moment of inertia

## iv. References

* See the Newtonian-system API map.
-/

@[expose] public noncomputable section

open scoped Classical BigOperators InnerProductSpace

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame

variable {d : ℕ}

/-!
## A. Particle moment of inertia
-/

/-- The mass-weighted squared distance of a particle from its frame's origin. -/
def Particle.momentOfInertia {S : NewtonianSystem d} (p : S.Particle) (t : ℝ) : ℝ :=
  p.mass.val * ‖p.pos t‖ ^ 2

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
## B. System moment of inertia
-/

variable (S : NewtonianSystem d)

/-- The total mass-weighted squared distance to the inertial frame's origin. -/
def momentOfInertia (t : ℝ) : ℝ :=
  ∑ p : S.Particle, p.momentOfInertia t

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
