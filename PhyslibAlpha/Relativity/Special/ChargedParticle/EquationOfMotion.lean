/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Relativity.Special.ChargedParticle.Momentum
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Nat.Choose.Multinomial
public import Physlib.Mathematics.InnerProductSpace.Basic
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.LorentzForce
/-!

# Relativistic motion of a charged particle

Newton's equation for the relativistic momentum and the conservation of energy.

## i. Overview

In a fixed inertial frame a particle moves according to `dx/dt = v` and `dp/dt = F(t, x, v)`, where
the velocity `v = p / (γ m)` is a function of the momentum `p`. The equations differ from those of
nonrelativistic mechanics only in the relation between momentum and velocity. For a charged particle
`F` is the Lorentz force `q (E + v ⨯ B)`, in SI units. Radiation by the particle is neglected.

The motion is described by the position and the momentum together. The magnetic force does no work,
so that the kinetic energy `(γ - 1) m c²` changes at the rate `q ⟪E, v⟫`. The conservation laws are
those of nonrelativistic mechanics. In a magnetic field without an electric field the Lorentz factor
and the speed are constant. The conservation of the energy in a static electric potential is in the
module `Energy` of this directory.

The nonrelativistic equation of motion of a charged particle is `ChargedParticle.IsSolution`. Here
the force `F` is general, so that further forces such as the reaction to radiation can be added to
the Lorentz force. The declarations are in the namespace `ClassicalMechanics.ChargedParticle` of the
particle.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory` : Solutions of the relativistic
  equation of motion.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.norm_velocity_lt` : The speed is less
  than the speed of light.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.deriv_relativisticKineticEnergy` :
  The kinetic energy changes at the rate given by the power of the force.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.lorentzFactor_conserved` : The
  Lorentz factor is constant in a magnetic field without an electric field.

## iii. Table of contents

- A. The equation of motion
- B. The kinetic energy
- C. Motion in a magnetic field

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, sections 12.1 and 12.2,
  equation (12.1) on page 579 for the equation of motion and equation (12.37) on page 585 for the
  constant energy in a magnetic field. Gaussian units are used there. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle

/-!

## A. The equation of motion

-/

/-- The position `x` and the momentum `p` are a relativistic trajectory of the particle `s`
under the force `F t x v`, which may depend on time, position and velocity. The velocity is that
of a particle with the momentum `p`, and the rate of change of the momentum is the force. -/
structure IsRelativisticTrajectory (s : ChargedParticle) (c : SpeedOfLight)
    (F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : Time → Space) (p : Time → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The position is a differentiable function of time. -/
  differentiable_position : Differentiable ℝ x
  /-- The momentum is a differentiable function of time. -/
  differentiable_momentum : Differentiable ℝ p
  /-- The rate of change of the position is the velocity `p / (γ m)`. -/
  velocity_eq : ∀ t, ∂ₜᵥ x t = s.relativisticVelocity c (p t)
  /-- The rate of change of the momentum is the force. -/
  newton_second_law : ∀ t, ∂ₜ p t = F t (x t) (∂ₜᵥ x t)

/-- A function of time with zero derivative is constant. -/
private lemma eq_of_deriv_eq_zero {W : Time → ℝ} (hW : Differentiable ℝ W)
    (h : ∀ t, ∂ₜ W t = 0) (t t' : Time) : W t = W t' := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hW (fun t => ?_) t t'
  ext y
  rw [y.eq_one_smul, map_smul, ← Time.deriv_eq, h]
  simp

namespace IsRelativisticTrajectory

variable {s : ChargedParticle} {c : SpeedOfLight} {x : Time → Space}
  {p : Time → EuclideanSpace ℝ (Fin 3)}
  {F : Time → Space → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {E : ElectricField} {B : MagneticField}

/-- The speed along a relativistic trajectory is less than the speed of light. -/
lemma norm_velocity_lt (h : s.IsRelativisticTrajectory c F x p) (t : Time) : ‖∂ₜᵥ x t‖ < c := by
  rw [h.velocity_eq]
  exact s.norm_relativisticVelocity_lt c _

/-- The momentum along a relativistic trajectory is determined by the velocity. -/
lemma eq_relativisticMomentum (h : s.IsRelativisticTrajectory c F x p) (t : Time) :
    p t = s.relativisticMomentum c (∂ₜᵥ x t) := by
  rw [h.velocity_eq, relativisticMomentum_relativisticVelocity]

/-!

## B. The kinetic energy

-/

/-- The rate of change of the relativistic kinetic energy is the power delivered by the force. -/
lemma deriv_relativisticKineticEnergy (h : s.IsRelativisticTrajectory c F x p) (t : Time) :
    ∂ₜ (fun t => s.relativisticKineticEnergy c (p t)) t = ⟪F t (x t) (∂ₜᵥ x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [ChargedParticle.deriv_relativisticKineticEnergy h.differentiable_momentum,
    h.newton_second_law,
    ← h.velocity_eq]

/-- In electric and magnetic fields the relativistic kinetic energy changes at the rate
`q ⟪E, v⟫`. -/
lemma deriv_relativisticKineticEnergy_lorentzForce
    (h : s.IsRelativisticTrajectory c (s.lorentzForce E B) x p) (t : Time) :
    ∂ₜ (fun t => s.relativisticKineticEnergy c (p t)) t = s.charge * ⟪E t (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [h.deriv_relativisticKineticEnergy, inner_lorentzForce_velocity]

/-!

## C. Motion in a magnetic field

-/

/-- The relativistic kinetic energy is constant in a magnetic field without an electric field. -/
lemma relativisticKineticEnergy_conserved
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) :
    s.relativisticKineticEnergy c (p t) = s.relativisticKineticEnergy c (p t') := by
  refine eq_of_deriv_eq_zero
    (differentiable_relativisticKineticEnergy h.differentiable_momentum) (fun t => ?_) t t'
  rw [h.deriv_relativisticKineticEnergy_lorentzForce]
  simp

/-- The magnitude of the momentum is constant in a magnetic field without an electric field. -/
lemma norm_momentum_conserved
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) : ‖p t‖ = ‖p t'‖ :=
  (s.relativisticKineticEnergy_eq_iff c _ _).mp
    (h.relativisticKineticEnergy_conserved t t')

/-- The Lorentz factor is constant in a magnetic field without an electric field. -/
lemma lorentzFactor_conserved
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) :
    s.lorentzFactor c (p t) = s.lorentzFactor c (p t') :=
  (s.lorentzFactor_eq_iff c _ _).mpr (h.norm_momentum_conserved t t')

/-- The speed is constant in a magnetic field without an electric field. -/
lemma norm_velocity_conserved
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t t' : Time) :
    ‖∂ₜᵥ x t‖ = ‖∂ₜᵥ x t'‖ := by
  rw [h.velocity_eq, h.velocity_eq, relativisticVelocity, relativisticVelocity, norm_smul,
    norm_smul, h.lorentzFactor_conserved t t',
    h.norm_momentum_conserved t t']

end IsRelativisticTrajectory

end ChargedParticle

end ClassicalMechanics
