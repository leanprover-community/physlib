/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Power
public import Physlib.SpaceAndTime.Time.Derivatives
public import PhyslibAlpha.SpaceAndTime.ReferenceFrame.Laboratory
/-!

# A particle on a path in space

A path in space that obeys Newton's second law, as a Newtonian system of one particle.

## i. Overview

The equation of motion of a particle in a given field is a condition on a path in space, a function
from `Time` to `Space`. A `ClassicalMechanics.PointParticle.NewtonianSystem` has the positions of
the particles and the forces on them as functions of time, in the coordinates of an inertial frame.

This module takes a particle on a path in space to the laboratory frame. If the product of its mass
and its acceleration is the force `F t` at every time `t`, then it is a Newtonian system with `F` as
the only external force and without internal forces. The momentum, the kinetic energy and the power
of this system are those of the particle on its path, so that the results on Newtonian systems hold
for the path. The force may come from a law that depends on the position and the velocity, evaluated
along the path.

## ii. Key results

- `ClassicalMechanics.ReferenceFrame.Particle.ofPath` : A path in space as a point particle.
- `ClassicalMechanics.PointParticle.NewtonianSystem.ofPath` : A path that obeys Newton's second law
  as a Newtonian system.
- `ClassicalMechanics.PointParticle.NewtonianSystem.momentum_ofPath`,
  `ClassicalMechanics.PointParticle.NewtonianSystem.kineticEnergy_ofPath`,
  `ClassicalMechanics.PointParticle.NewtonianSystem.totalPower_ofPath` : Its momentum, kinetic
  energy and power.

## iii. Table of contents

- A. The point particle
- B. The Newtonian system
- C. Momentum, kinetic energy and power

## iv. References

* H. Goldstein, C. Poole and J. Safko, Classical Mechanics. [ref: goldstein_classicalmechanics],
  Chapter 1.
-/

@[expose] public section

namespace ClassicalMechanics

open Time ReferenceFrame InnerProductSpace
open scoped Classical

variable {d : ℕ}

/-!

## A. The point particle

-/

namespace ReferenceFrame

/-- The net force on the target of a single external force is this force. -/
lemma netForce_singleton {frame : ReferenceFrame d} {Object : Type} (force : frame.Force Object)
    (t : ℝ) : netForce force.target 0 {force} t = force.value t := by
  rw [netForce, Finset.sum_filter, Finset.sum,
    Multiset.map_univ _ fun f : frame.Force Object => if f.target = force.target then f t else 0]
  simp

namespace Particle

variable {x : Time → Space d}

/-- The derivative of the position in the laboratory frame is the velocity. -/
private lemma hasDerivAt_toLaboratory_position (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun t : ℝ => toLaboratory (x ⟨t⟩ -ᵥ (0 : Space d)))
      (toLaboratory (∂ₜᵥ x ⟨t⟩)) t := by
  have h := hasDerivAt_comp_toRealCLE_symm (fun s => x s -ᵥ (0 : Space d)) t
    ((Space.vsub_differentiable _).comp hx _)
  rw [Time.deriv_eq, ← derivVec_eq_fderiv_vsub] at h
  exact toLaboratory.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h

/-- The derivative of the velocity in the laboratory frame is the acceleration. -/
private lemma hasDerivAt_toLaboratory_velocity (hv : Differentiable ℝ (∂ₜᵥ x)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => toLaboratory (∂ₜᵥ x ⟨t⟩)) (toLaboratory (∂ₜ (∂ₜᵥ x) ⟨t⟩)) t :=
  toLaboratory.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_comp_toRealCLE_symm _ t (hv _))

/-- The point particle of mass `m` in the laboratory frame that moves on the path `x`. -/
noncomputable def ofPath (m : ℝ+) (x : Time → Space d) (hx : Differentiable ℝ x)
    (hv : Differentiable ℝ (∂ₜᵥ x)) : (laboratory d).Particle where
  mass := m
  pos t := toLaboratory (x ⟨t⟩ -ᵥ (0 : Space d))
  pos_twice_differentiable := by
    refine ⟨fun t => (hasDerivAt_toLaboratory_position hx t).differentiableAt, ?_⟩
    rw [funext fun t => (hasDerivAt_toLaboratory_position hx t).deriv]
    exact fun t => (hasDerivAt_toLaboratory_velocity hv t).differentiableAt

variable (m : ℝ+) (hx : Differentiable ℝ x) (hv : Differentiable ℝ (∂ₜᵥ x))

/-- The point particle moves on the given path. -/
@[simp]
lemma pointInSpace_ofPath (t : ℝ) : (ofPath m x hx hv).pointInSpace t = x ⟨t⟩ := by
  rw [pointInSpace, ofPath, dispEquiv_toLaboratory]
  exact vsub_vadd _ _

/-- The velocity of the point particle is that of the path. -/
@[simp]
lemma velocity_ofPath (t : ℝ) : (ofPath m x hx hv).velocity t = toLaboratory (∂ₜᵥ x ⟨t⟩) :=
  (hasDerivAt_toLaboratory_position hx t).deriv

/-- The acceleration of the point particle is that of the path. -/
@[simp]
lemma acceleration_ofPath (t : ℝ) :
    (ofPath m x hx hv).acceleration t = toLaboratory (∂ₜ (∂ₜᵥ x) ⟨t⟩) := by
  rw [acceleration, funext (velocity_ofPath m hx hv)]
  exact (hasDerivAt_toLaboratory_velocity hv t).deriv

end Particle

end ReferenceFrame

/-!

## B. The Newtonian system

-/

namespace PointParticle.NewtonianSystem

variable {m : ℝ+} {x : Time → Space d} {F : Time → EuclideanSpace ℝ (Fin d)}

/-- The Newtonian system of one particle of mass `m` on the path `x`, which obeys Newton's second
law with the force `F t` at the time `t`. The force is external and there are no internal forces. -/
noncomputable def ofPath (hx : Differentiable ℝ x) (hv : Differentiable ℝ (∂ₜᵥ x))
    (hF : ∀ t, (m : ℝ) • ∂ₜ (∂ₜᵥ x) t = F t) : NewtonianSystem d where
  frame := laboratory d
  frame_inertial := laboratory_isInertial
  particles := {Particle.ofPath m x hx hv}
  internalForces := 0
  externalForces := {⟨fun t => toLaboratory (F ⟨t⟩), ⟨Particle.ofPath m x hx hv, ⟨0, by simp⟩⟩⟩}
  newton_second_law p := by
    obtain rfl : p = ⟨Particle.ofPath m x hx hv, ⟨0, by simp⟩⟩ :=
      Fintype.card_le_one_iff.mp (by rw [Multiset.card_coe, Multiset.card_singleton]) _ _
    funext t
    refine (netForce_singleton _ t).trans ?_
    change toLaboratory (F ⟨t⟩) = (m : ℝ) • (Particle.ofPath m x hx hv).acceleration t
    rw [Particle.acceleration_ofPath, ← map_smul, hF]
  newton_third_law := rfl

variable (hx : Differentiable ℝ x) (hv : Differentiable ℝ (∂ₜᵥ x))
  (hF : ∀ t, (m : ℝ) • ∂ₜ (∂ₜᵥ x) t = F t)

/-- The particle of the system. -/
private noncomputable def particleOfPath : (ofPath hx hv hF).Particle :=
  ⟨Particle.ofPath m x hx hv, ⟨0, Multiset.count_pos.mpr (Multiset.mem_singleton_self _)⟩⟩

/-- A sum over the particles of the system has one term. -/
private lemma sum_ofPath {M : Type*} [AddCommMonoid M] (f : (ofPath hx hv hF).Particle → M) :
    ∑ p, f p = f (particleOfPath hx hv hF) := by
  have : Subsingleton (ofPath hx hv hF).Particle :=
    Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Multiset.card_coe]; exact (Multiset.card_singleton _).le)
  exact Fintype.sum_subsingleton f _

/-!

## C. Momentum, kinetic energy and power

-/

/-- The net external force on the system is the given force. -/
@[simp]
lemma netExternalForce_ofPath (t : ℝ) :
    (ofPath hx hv hF).netExternalForce t = toLaboratory (F ⟨t⟩) := by
  rw [netExternalForce_eq_sum]
  exact Multiset.sum_singleton _

/-- The momentum of the system is the mass times the velocity on the path. -/
@[simp]
lemma momentum_ofPath (t : ℝ) :
    (ofPath hx hv hF).momentum t = toLaboratory ((m : ℝ) • ∂ₜᵥ x ⟨t⟩) := by
  rw [momentum, sum_ofPath, map_smul]
  exact congrArg ((m : ℝ) • ·) (Particle.velocity_ofPath m hx hv t)

/-- The kinetic energy of the system is half the mass times the squared speed on the path. -/
@[simp]
lemma kineticEnergy_ofPath (t : ℝ) :
    (ofPath hx hv hF).kineticEnergy t = m * ‖∂ₜᵥ x ⟨t⟩‖ ^ 2 / 2 := by
  rw [kineticEnergy_eq_sum, sum_ofPath, ← toLaboratory.norm_map]
  exact congrArg (fun v => (m : ℝ) * ‖v‖ ^ 2 / 2) (Particle.velocity_ofPath m hx hv t)

/-- The power delivered to the system is the inner product of the velocity and the force. -/
@[simp]
lemma totalPower_ofPath (t : ℝ) :
    (ofPath hx hv hF).totalPower t = ⟪∂ₜᵥ x ⟨t⟩, F ⟨t⟩⟫_ℝ := by
  rw [totalPower_eq_sum, sum_ofPath, ← toLaboratory.inner_map_map]
  exact congrArg₂ (fun v w => ⟪v, w⟫_ℝ) (Particle.velocity_ofPath m hx hv t)
    (netForce_singleton _ t)

end PointParticle.NewtonianSystem

end ClassicalMechanics
