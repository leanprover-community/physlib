/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Physlib.ClassicalMechanics.Pendulum.CoplanarDoublePendulum.Basic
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
- `energy_conservation_of_equationOfMotion` shows the energy is conserved along smooth
  solutions of the equations of motion.

## iii. Table of contents

- A. The energy
- B. Energy conservation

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

/-!
## B. Energy conservation
-/

/-- The angular velocities of the motion in the chart of the two angles are the time
derivatives of the two lifts. -/
lemma deriv_angles (h₁ : Differentiable ℝ φ₁) (h₂ : Differentiable ℝ φ₂) (t : Time) :
    ∂ₜ (fun s => !₂[φ₁ s 0, φ₂ s 0]) t = !₂[∂ₜ φ₁ t 0, ∂ₜ φ₂ t 0] := by
  rw [Time.deriv_toLp_two (by fun_prop) (by fun_prop), Time.deriv_euclid h₁,
    Time.deriv_euclid h₂]

/-- Energy conservation: along a smooth motion satisfying the equations of motion, the energy at
any time equals its initial value. -/
lemma energy_conservation_of_equationOfMotion (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂)
    (h : EquationOfMotion P (fun s => !₂[φ₁ s 0, φ₂ s 0])) (t : Time) :
    energy P φ₁ φ₂ t = energy P φ₁ φ₂ 0 := by
  have d₁ : Differentiable ℝ φ₁ := h₁.differentiable (by simp)
  have d₂ : Differentiable ℝ φ₂ := h₂.differentiable (by simp)
  have v₁ := Time.deriv_differentiable_of_contDiff φ₁ h₁
  have v₂ := Time.deriv_differentiable_of_contDiff φ₂ h₂
  have hv : ∂ₜ (fun s => !₂[φ₁ s 0, φ₂ s 0]) = fun s => !₂[∂ₜ φ₁ s 0, ∂ₜ φ₂ s 0] :=
    funext (deriv_angles φ₁ φ₂ d₁ d₂)
  -- The equations of motion are stated in the chart; move them to the two lifts.
  have dq : ∀ f g : Time → EuclideanSpace ℝ (Fin 1), Differentiable ℝ f → Differentiable ℝ g →
      Differentiable ℝ fun s => !₂[f s 0, g s 0] := fun f g hf hg =>
    differentiable_euclidean.mpr fun j => by fin_cases j <;> simp <;> fun_prop
  rw [equationOfMotion_iff P _ (dq _ _ d₁ d₂) (by rw [hv]; exact dq _ _ v₁ v₂), hv,
    funext (deriv_angles (∂ₜ φ₁) (∂ₜ φ₂) v₁ v₂)] at h
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (by rw [energy_eq P φ₁ φ₂ d₁ d₂]; fun_prop)
  intro s
  ext p
  have := h s
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at this
  rw [p.eq_one_smul, map_smul, ← Time.deriv_eq, energy_deriv P φ₁ φ₂ h₁ h₂, this.1, this.2]
  simp

end CoplanarDoublePendulum

end ClassicalMechanics
