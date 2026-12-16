/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.KineticEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power in a Newtonian system

Total power, work, and the work–energy theorem for a Newtonian particle system.

## i. Overview

The power delivered to a particle is the inner product of its velocity with the net force
acting on it. Newton's second law identifies this power with the rate of change of the
particle's kinetic energy. Summing over particles gives the total power. Its integral over
an oriented time interval defines the work done on the system. When the total power is
interval integrable, this work equals the change in total kinetic energy.

## ii. Key results

- `totalPower` sums the powers delivered to the particles.
- `work` integrates the total power over an oriented time interval.
- `hasDerivAt_kineticEnergy_totalPower` gives the instantaneous work–energy relation.
- `kineticEnergy_sub_eq_work` equates the change in total kinetic energy to the work done.

## iii. Table of contents

- A. Total power and kinetic energy

## iv. References

* [ref: goldstein_classicalmechanics], Chapter 1.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical InnerProductSpace

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame MeasureTheory

variable {d : ℕ} (system : NewtonianSystem d)

/-!
## A. Total power and kinetic energy
-/

/-- The total power delivered by the internal and external forces at time `t`. -/
def totalPower (t : ℝ) : ℝ :=
  ∑ p : system.Particle,
    ⟪p.velocity t, netForce p system.internalForces system.externalForces t⟫_ℝ

/-- Total power is the sum over particles of velocity paired with net force. -/
lemma totalPower_eq_sum (t : ℝ) :
    system.totalPower t =
      ∑ p : system.Particle,
        ⟪p.velocity t, netForce p system.internalForces system.externalForces t⟫_ℝ := rfl

/-- The work done on the system by all forces over the oriented time interval from `a` to `b`. -/
def work (a b : ℝ) : ℝ := ∫ t in a..b, system.totalPower t

/-- The time derivative of total kinetic energy is the total power delivered to the system. -/
lemma hasDerivAt_kineticEnergy_totalPower (t : ℝ) :
    HasDerivAt system.kineticEnergy (system.totalPower t) t := by
  rw [show system.kineticEnergy = _ from funext system.kineticEnergy_eq_sum,
    system.totalPower_eq_sum]
  refine HasDerivAt.fun_sum fun p _ => ?_
  have hforce : netForce p system.internalForces system.externalForces t =
      p.mass.val • p.acceleration t :=
    congrFun (system.newton_second_law p) t
  rw [hforce, real_inner_smul_right]
  exact p.hasDerivAt_kineticEnergy t

/-- The change in total kinetic energy equals the integral of the total power over the
oriented time interval from `a` to `b`. -/
lemma kineticEnergy_sub_eq_integral_totalPower (a b : ℝ)
    (h : IntervalIntegrable system.totalPower volume a b) :
    system.kineticEnergy b - system.kineticEnergy a = ∫ t in a..b, system.totalPower t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => system.hasDerivAt_kineticEnergy_totalPower t) h).symm

/-- The work–energy theorem for the work done on the particle system from `a` to `b`. -/
lemma kineticEnergy_sub_eq_work (a b : ℝ) (h : IntervalIntegrable system.totalPower volume a b) :
    system.kineticEnergy b - system.kineticEnergy a = system.work a b :=
  system.kineticEnergy_sub_eq_integral_totalPower a b h

end ClassicalMechanics.PointParticle.NewtonianSystem
