/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Torque

/-!
# Angular momentum of a Newtonian system

Angular-momentum balance and conservation for particles with central internal forces.

## i. Overview

Angular momentum is measured about the inertial frame's origin. Positions, momenta and forces
are expressed in fixed geometric coordinates using the frame's displacement isometry at time
zero. This uses the geometric metric even when the frame's coordinate basis is not orthonormal.
For central internal forces, Newton's third law cancels internal torques in pairs.
The total angular momentum then changes at the rate of the net external torque.

## ii. Key results

- `Particle.hasDerivAt_angularMomentum` gives the torque on one particle.
- `hasDerivAt_angularMomentum` gives the angular-momentum balance of the whole system.
- `angularMomentum_eq_of_netExternalTorque_eq_zero` gives angular-momentum conservation.

## iii. Table of contents

- A. Angular momentum
- B. Angular-momentum balance and conservation

## iv. References

* See the Newtonian-system API map.
-/

@[expose] public noncomputable section

open scoped Classical Matrix

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame

variable (system : NewtonianSystem 3)

/-!
## A. Angular momentum
-/

/-- A particle's angular momentum about the frame origin in fixed geometric components. -/
def Particle.angularMomentum {system : NewtonianSystem 3} (p : system.Particle) (t : ℝ) :
    Fin 3 → ℝ :=
  system.frame.spatialCoords 0 (p.pos t) ⨯₃ system.frame.spatialCoords 0 (p.momentum t)

/-- Angular momentum is the cross product of position and momentum in fixed geometric
components. -/
lemma Particle.angularMomentum_eq {system : NewtonianSystem 3} (p : system.Particle) (t : ℝ) :
    p.angularMomentum t =
      system.frame.spatialCoords 0 (p.pos t) ⨯₃ system.frame.spatialCoords 0 (p.momentum t) := rfl

/-- The sum of the particles' angular momenta about the frame origin. -/
def angularMomentum (t : ℝ) : Fin 3 → ℝ :=
  ∑ p : system.Particle, p.angularMomentum t

/-- A particle's angular momentum changes at the rate of its net torque. -/
lemma Particle.hasDerivAt_angularMomentum {system : NewtonianSystem 3}
    (p : system.Particle) (t : ℝ) :
    HasDerivAt p.angularMomentum
      (system.frame.spatialCoords 0 (p.pos t) ⨯₃
        system.frame.spatialCoords 0
          (netForce p system.internalForces system.externalForces t)) t := by
  have hp : HasDerivAt p.pos (p.velocity t) t :=
    (p.1.pos_twice_differentiable.1 t).hasDerivAt
  have hv : HasDerivAt p.velocity (p.acceleration t) t :=
    (p.1.pos_twice_differentiable.2 t).hasDerivAt
  have hm : HasDerivAt p.momentum (p.mass.val • p.acceleration t) t :=
    hv.const_smul p.mass.val
  have hforce : netForce p system.internalForces system.externalForces t =
      p.mass.val • p.acceleration t :=
    congrFun (system.newton_second_law p) t
  have hmom : p.momentum = fun s => p.mass.val • p.velocity s := rfl
  rw [hforce, show p.angularMomentum = _ from funext p.angularMomentum_eq]
  simpa only [hmom, Function.comp_apply, ContinuousLinearEquiv.coe_coe, map_smul, cross_self,
    smul_zero, zero_add] using
    ((system.frame.spatialCoords 0).hasFDerivAt.comp_hasDerivAt t hp).crossProduct
      ((system.frame.spatialCoords 0).hasFDerivAt.comp_hasDerivAt t hm)

/-!
## B. Angular-momentum balance and conservation
-/

/-- Total angular momentum changes at the rate of the external torque if internal forces
are central. -/
lemma hasDerivAt_angularMomentum
    (hcentral : ∀ f : system.InternalForce, f.Central) (t : ℝ) :
    HasDerivAt system.angularMomentum (system.netExternalTorque t) t := by
  rw [← system.sum_torque_eq_netExternalTorque hcentral t]
  exact HasDerivAt.fun_sum fun p _ => p.hasDerivAt_angularMomentum t

/-- If internal forces are central and the external torque vanishes, total angular momentum
is the same at any two times. -/
lemma angularMomentum_eq_of_netExternalTorque_eq_zero
    (hcentral : ∀ f : system.InternalForce, f.Central)
    (hExt : system.netExternalTorque = 0) (t t₀ : ℝ) :
    system.angularMomentum t = system.angularMomentum t₀ := by
  have hd (u : ℝ) : HasDerivAt system.angularMomentum 0 u := by
    simpa only [hExt, Pi.zero_apply] using system.hasDerivAt_angularMomentum hcentral u
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t t₀

end ClassicalMechanics.PointParticle.NewtonianSystem
