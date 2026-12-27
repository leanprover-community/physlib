/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Physlib.ClassicalMechanics.Pendulum.CoplanarDoublePendulum
/-!

# The energy of the coplanar double pendulum

The kinetic plus the potential energy of the double pendulum, and its rate of change.

## i. Overview

The energy of the double pendulum along a motion given by two lifts of the angles is the
`kineticEnergy` of the two bobs plus their gravitational `potentialEnergy`, both defined through
the positions of the bobs in physical space. Written out in the angles it is
`½ (m₁ + m₂) ℓ₁² φ̇₁² + ½ m₂ ℓ₂² φ̇₂² + m₂ ℓ₁ ℓ₂ φ̇₁ φ̇₂ cos (φ₁ - φ₂)
- (m₁ + m₂) g ℓ₁ cos φ₁ - m₂ g ℓ₂ cos φ₂`. Its time derivative pairs the angular velocities with
the left sides of the equations of motion, as for the simple pendulum in
`SimplePendulum.energy_deriv`.

## ii. Key results

- `energy` is the kinetic plus the potential energy, and `energy_eq` writes it out.
- `energy_deriv` computes its rate of change.

## iii. Table of contents

- A. The energy

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §6. [ref: landau_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics

namespace CoplanarDoublePendulum

open Time SimplePendulum.Trajectory
open scoped ContDiff

variable (P : CoplanarDoublePendulum) (φ₁ φ₂ : Time → EuclideanSpace ℝ (Fin 1))

/-!
## A. The energy
-/

/-- The energy of the double pendulum along the motion given by two lifts of the angles: its
`kineticEnergy` plus its gravitational `potentialEnergy`. -/
noncomputable def energy (t : Time) : ℝ :=
  kineticEnergy P φ₁ φ₂ t + ConfigurationSpace.potentialEnergy P ⟨ofLift φ₁ t, ofLift φ₂ t⟩

/-- The energy written out in the angles and the angular velocities. -/
lemma energy_eq (h₁ : Differentiable ℝ φ₁) (h₂ : Differentiable ℝ φ₂) :
    energy P φ₁ φ₂ = fun t =>
      1 / 2 * (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * ((∂ₜ φ₁ t) 0) ^ 2 +
        1 / 2 * P.m₂ * P.ℓ₂ ^ 2 * ((∂ₜ φ₂ t) 0) ^ 2 +
        P.m₂ * P.ℓ₁ * P.ℓ₂ * (∂ₜ φ₁ t) 0 * (∂ₜ φ₂ t) 0 * Real.cos (φ₁ t 0 - φ₂ t 0) -
        ((P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (φ₁ t 0) +
          P.m₂ * P.g * P.ℓ₂ * Real.cos (φ₂ t 0)) := by
  funext t
  rw [energy, kineticEnergy_eq P φ₁ φ₂ h₁ h₂ t, potentialEnergy_ofLift]
  ring

/-- The rate of change of the energy: each angular velocity times the left side of the
corresponding equation of motion of `equationOfMotion_iff`. -/
lemma energy_deriv (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂) (t : Time) :
    ∂ₜ (energy P φ₁ φ₂) t =
      ∂ₜ φ₁ t 0 * ((P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * ∂ₜ (∂ₜ φ₁) t 0 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ (∂ₜ φ₂) t 0 * Real.cos (φ₁ t 0 - φ₂ t 0) +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ φ₂ t 0 ^ 2 * Real.sin (φ₁ t 0 - φ₂ t 0) +
          (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.sin (φ₁ t 0)) +
        ∂ₜ φ₂ t 0 * (P.m₂ * P.ℓ₂ ^ 2 * ∂ₜ (∂ₜ φ₂) t 0 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ (∂ₜ φ₁) t 0 * Real.cos (φ₁ t 0 - φ₂ t 0) -
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ φ₁ t 0 ^ 2 * Real.sin (φ₁ t 0 - φ₂ t 0) +
          P.m₂ * P.g * P.ℓ₂ * Real.sin (φ₂ t 0)) := by
  have d₁ : Differentiable ℝ φ₁ := h₁.differentiable (by simp)
  have d₂ : Differentiable ℝ φ₂ := h₂.differentiable (by simp)
  have v₁ := Time.deriv_differentiable_of_contDiff φ₁ h₁
  have v₂ := Time.deriv_differentiable_of_contDiff φ₂ h₂
  rw [energy_eq P φ₁ φ₂ d₁ d₂, Time.deriv_eq]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_const_mul,
    fderiv_fun_mul, fderiv_fun_pow, fderiv_cos]
  simp [Time.fderiv_euclid d₁, Time.fderiv_euclid d₂, Time.fderiv_euclid v₁,
    Time.fderiv_euclid v₂, ← Time.deriv_eq]
  ring

end CoplanarDoublePendulum

end ClassicalMechanics
