/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Relativity.Special.ChargedParticle.EquationOfMotion
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Energy
/-!

# The relativistic energy of a charged particle

The total energy `γ m c² + q φ(x)` of a charged particle and its conservation in a static electric
potential.

## i. Overview

The relativistic energy of a particle with the momentum `p` at the position `x` in the electric
potential `φ` is `γ m c² + q φ(x)`. It is the sum of the rest energy `m c²`, the kinetic energy
`(γ - 1) m c²` and the potential energy `q φ(x)`. The magnetic force does no work. So in a magnetic
field, which may depend on time and space, and an electric field `-∇ φ` whose potential does not
depend on time, the relativistic energy is constant along a trajectory.

The nonrelativistic energy `m ‖v‖² / 2 + q φ(x)` is `ChargedParticle.energy`. The declarations are
in the namespace `ClassicalMechanics.ChargedParticle` of the particle.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.relativisticEnergy` : The total energy `γ m c² + q φ(x)`.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.relativisticEnergy_conserved` : The
  energy is constant in a magnetic field and a static electric potential.

## iii. Table of contents

- A. The relativistic energy
- B. Conservation of the energy

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 12.1, equation
  (12.3) on page 580 for the energy `γ m c² + e Φ`. Gaussian units are used there.
  [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle

/-!

## A. The relativistic energy

-/

/-- The total energy `γ m c² + q φ(x)` of the particle `s` with the position `x` and the momentum
`p` in the static electric potential `φ`. It includes the rest energy `m c²`. -/
noncomputable def relativisticEnergy (s : ChargedParticle) (c : SpeedOfLight) (φ : Space → ℝ)
    (x : Space) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.lorentzFactor c p * (s.mass * c ^ 2) + s.potentialEnergy φ x

/-- The relativistic energy is the sum of the kinetic energy `(γ - 1) m c²`, the potential energy
`q φ(x)` and the rest energy `m c²`. -/
lemma relativisticEnergy_eq (s : ChargedParticle) (c : SpeedOfLight) (φ : Space → ℝ) (x : Space)
    (p : EuclideanSpace ℝ (Fin 3)) : s.relativisticEnergy c φ x p =
      s.relativisticKineticEnergy c p + s.potentialEnergy φ x + s.mass * c ^ 2 := by
  rw [relativisticEnergy, relativisticKineticEnergy]
  ring

/-!

## B. Conservation of the energy

-/

/-- A function of time with zero derivative is constant. -/
private lemma eq_of_deriv_eq_zero {W : Time → ℝ} (hW : Differentiable ℝ W)
    (h : ∀ t, ∂ₜ W t = 0) (t t' : Time) : W t = W t' := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hW (fun t => ?_) t t'
  ext y
  rw [y.eq_one_smul, map_smul, ← Time.deriv_eq, h]
  simp

namespace IsRelativisticTrajectory

variable {s : ChargedParticle} {c : SpeedOfLight} {B : Time → Space → EuclideanSpace ℝ (Fin 3)}
  {x : Time → Space} {p : Time → EuclideanSpace ℝ (Fin 3)}

/-- The relativistic energy `γ m c² + q φ(x)` has zero rate of change in a magnetic field, which
may depend on time and space, and an electric field `-∇ φ` whose potential does not depend on time.
The potential has to be differentiable only at the points of the trajectory. -/
lemma deriv_relativisticEnergy {φ : Space → ℝ}
    (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (fun _ => -∇ φ) B) x p) (t : Time) :
    ∂ₜ (fun t => s.relativisticEnergy c φ (x t) (p t)) t = 0 := by
  have hK := differentiable_relativisticKineticEnergy (s := s) (c := c) h.differentiable_momentum
  have hV := s.differentiable_potentialEnergy hφ h.differentiable_position
  simp only [relativisticEnergy_eq]
  rw [Time.deriv_add (fun t => s.relativisticKineticEnergy c (p t) + s.potentialEnergy φ (x t))
      (fun _ => s.mass * c ^ 2) ((hK.add hV) t) (differentiableAt_const _), Time.deriv_const,
    add_zero, Time.deriv_add _ _ (hK t) (hV t), h.deriv_relativisticKineticEnergy_lorentzForce,
    s.deriv_potentialEnergy (hφ t) h.differentiable_position, Pi.neg_apply, inner_neg_left]
  ring

/-- The relativistic energy `γ m c² + q φ(x)` is constant in a magnetic field, which may depend on
time and space, and an electric field `-∇ φ` whose potential does not depend on time. -/
lemma relativisticEnergy_conserved {φ : Space → ℝ}
    (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : s.IsRelativisticTrajectory c (s.lorentzForce (fun _ => -∇ φ) B) x p) (t t' : Time) :
    s.relativisticEnergy c φ (x t) (p t) = s.relativisticEnergy c φ (x t') (p t') := by
  have hK := differentiable_relativisticKineticEnergy (s := s) (c := c) h.differentiable_momentum
  have hV := s.differentiable_potentialEnergy hφ h.differentiable_position
  have hE : Differentiable ℝ fun t => s.relativisticEnergy c φ (x t) (p t) := by
    simp only [relativisticEnergy_eq]
    exact (hK.add hV).add_const _
  exact eq_of_deriv_eq_zero hE (h.deriv_relativisticEnergy hφ) t t'

end IsRelativisticTrajectory

end ChargedParticle

end ClassicalMechanics
