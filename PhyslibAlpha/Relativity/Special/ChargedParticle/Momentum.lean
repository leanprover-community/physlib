/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
public import Physlib.Relativity.SpeedOfLight
public import Physlib.SpaceAndTime.Time.Derivatives
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# Relativistic momentum, velocity and energy

The Lorentz factor, the velocity and the kinetic energy of a particle as functions of its momentum.

## i. Overview

A particle of rest mass `m` with the momentum `p` has the Lorentz factor `γ = √(1 + ‖p‖² / (m c)²)`,
the velocity `v = p / (γ m)` and the kinetic energy `(γ - 1) m c²`. This is the kinetic momentum.
The canonical momentum of a charged particle contains in addition the charge times the vector
potential, in SI units.

The momentum is the independent variable, because every vector is a possible momentum. That the
speed is less than the speed of light is then a result. The momentum is recovered from the velocity
by `p = γ m v`, where `γ` is the Lorentz factor `1 / √(1 - ‖v‖² / c²)` of Physlib.

The kinetic energy changes at the rate `⟪dp/dt, v⟫` for every motion, as in nonrelativistic
mechanics.

The declarations extend the structure `ClassicalMechanics.ChargedParticle` of
`PhyslibAlpha/ClassicalMechanics/ChargedParticle`, which holds the nonrelativistic mechanics of the
particle, and they are in its namespace.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.lorentzFactor` : The Lorentz factor as a function of the
  momentum.
- `ClassicalMechanics.ChargedParticle.relativisticVelocity` : The velocity as a function of the
  momentum.
- `ClassicalMechanics.ChargedParticle.norm_relativisticVelocity_lt` : The speed is less than the
  speed of light.
- `ClassicalMechanics.ChargedParticle.lorentzFactor_eq_γ` : The Lorentz factor agrees with that of
  Physlib.
- `ClassicalMechanics.ChargedParticle.relativisticVelocity_eq_iff` : The relation between momentum
  and velocity is one to one for speeds less than the speed of light.
- `ClassicalMechanics.ChargedParticle.relativisticKineticEnergy` : The kinetic energy as a function
  of the momentum.
- `ClassicalMechanics.ChargedParticle.deriv_relativisticKineticEnergy` : The rate of change of the
  kinetic energy.

## iii. Table of contents

- A. The Lorentz factor
- B. The velocity
- C. The momentum as a function of the velocity
- D. The kinetic energy
- E. The rate of change of the kinetic energy

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 11.5, equations
  (11.46) on page 536, (11.49) on page 537, and (11.53) and (11.55) on page 538. [ref: jackson_1999]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 46, for the relativistic
  energy `m c² γ`. [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics

open Time InnerProductSpace

namespace ChargedParticle

variable (s : ChargedParticle) (c : SpeedOfLight)

/-!

## A. The Lorentz factor

-/

/-- The Lorentz factor `√(1 + ‖p‖² / (m c)²)` of a particle of rest mass `m` with the momentum
`p`. -/
noncomputable def lorentzFactor (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(1 + ‖p‖ ^ 2 / (s.mass * c) ^ 2)

/-- The square of the Lorentz factor is `1 + ‖p‖² / (m c)²`. -/
lemma lorentzFactor_sq (p : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p ^ 2 = 1 + ‖p‖ ^ 2 / (s.mass * c) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The Lorentz factor is at least one. -/
lemma one_le_lorentzFactor (p : EuclideanSpace ℝ (Fin 3)) : 1 ≤ s.lorentzFactor c p :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

/-- The Lorentz factor is positive. -/
lemma lorentzFactor_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < s.lorentzFactor c p :=
  one_pos.trans_le (s.one_le_lorentzFactor c p)

/-- The Lorentz factor is not zero. -/
@[simp]
lemma lorentzFactor_ne_zero (p : EuclideanSpace ℝ (Fin 3)) : s.lorentzFactor c p ≠ 0 :=
  (s.lorentzFactor_pos c p).ne'

/-- The Lorentz factor of a particle at rest is one. -/
@[simp]
lemma lorentzFactor_zero : s.lorentzFactor c 0 = 1 := by simp [lorentzFactor]

/-- Two momenta give the same Lorentz factor if and only if they have the same magnitude. -/
lemma lorentzFactor_eq_iff (p p' : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p = s.lorentzFactor c p' ↔ ‖p‖ = ‖p'‖ := by
  have hmc : (s.mass * c) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos s.mass_pos c.pos).ne'
  rw [← sq_eq_sq₀ (s.lorentzFactor_pos c p).le (s.lorentzFactor_pos c p').le, lorentzFactor_sq,
    lorentzFactor_sq, add_right_inj, div_left_inj₀ hmc,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-!

## B. The velocity

-/

/-- The velocity `p / (γ m)` of a particle of rest mass `m` with the momentum `p` and the Lorentz
factor `γ`. -/
noncomputable def relativisticVelocity (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (s.lorentzFactor c p * s.mass)⁻¹ • p

/-- The momentum is `γ m v`. -/
lemma lorentzFactor_mul_mass_smul_relativisticVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    (s.lorentzFactor c p * s.mass) • s.relativisticVelocity c p = p :=
  smul_inv_smul₀ (mul_ne_zero (s.lorentzFactor_ne_zero c p) s.mass_ne_zero) p

/-- The square of the speed in units of the speed of light is `1 - 1 / γ²`. -/
lemma norm_relativisticVelocity_div_sq (p : EuclideanSpace ℝ (Fin 3)) :
    (‖s.relativisticVelocity c p‖ / c) ^ 2 = 1 - 1 / s.lorentzFactor c p ^ 2 := by
  have hg := s.lorentzFactor_pos c p
  have hm := s.mass_pos
  have hc := c.pos
  have hp : ‖p‖ ^ 2 = (s.lorentzFactor c p ^ 2 - 1) * (s.mass * c) ^ 2 := by
    rw [lorentzFactor_sq]
    field_simp
    ring
  rw [relativisticVelocity, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), div_pow,
    mul_pow, hp]
  field_simp

/-- The speed of a particle with positive rest mass is less than the speed of light. -/
lemma norm_relativisticVelocity_lt (p : EuclideanSpace ℝ (Fin 3)) :
    ‖s.relativisticVelocity c p‖ < c := by
  have h : (‖s.relativisticVelocity c p‖ / c) ^ 2 < 1 := by
    rw [norm_relativisticVelocity_div_sq]
    have := s.lorentzFactor_pos c p
    exact sub_lt_self _ (by positivity)
  exact (div_lt_one c.pos).mp ((sq_lt_one_iff₀ (div_nonneg (norm_nonneg _) c.pos.le)).mp h)

/-- The Lorentz factor is the Lorentz factor of Physlib at the speed of the particle in units of the
speed of light. -/
lemma lorentzFactor_eq_γ (p : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p = LorentzGroup.γ (‖s.relativisticVelocity c p‖ / c) := by
  rw [LorentzGroup.γ, norm_relativisticVelocity_div_sq, sub_sub_cancel, one_div, one_div,
    Real.sqrt_inv, Real.sqrt_sq (s.lorentzFactor_pos c p).le, inv_inv]

/-!

## C. The momentum as a function of the velocity

-/

/-- The momentum `γ m v` of a particle of rest mass `m` with the velocity `v`, where
`γ = 1 / √(1 - ‖v‖² / c²)`. It has a physical meaning for `‖v‖ < c`. -/
noncomputable def relativisticMomentum (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (LorentzGroup.γ (‖v‖ / c) * s.mass) • v

/-- The momentum formed with the velocity that belongs to `p` is `p`. -/
@[simp]
lemma relativisticMomentum_relativisticVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    s.relativisticMomentum c (s.relativisticVelocity c p) = p := by
  rw [relativisticMomentum, ← lorentzFactor_eq_γ, lorentzFactor_mul_mass_smul_relativisticVelocity]

/-- The Lorentz factor at the momentum `γ m v` is `γ`, if the speed is less than the speed of
light. -/
lemma lorentzFactor_relativisticMomentum {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < c) :
    s.lorentzFactor c (s.relativisticMomentum c v) = LorentzGroup.γ (‖v‖ / c) := by
  have hm := s.mass_pos
  have hc := c.pos
  have hβ : (‖v‖ / c) ^ 2 < 1 :=
    (sq_lt_one_iff₀ (div_nonneg (norm_nonneg _) hc.le)).mpr ((div_lt_one hc).mpr hv)
  have h0 : 0 < 1 - (‖v‖ / c) ^ 2 := sub_pos.mpr hβ
  have hγ : 0 ≤ LorentzGroup.γ (‖v‖ / c) := by
    rw [LorentzGroup.γ]
    positivity
  have hγ2 : LorentzGroup.γ (‖v‖ / c) ^ 2 * (1 - (‖v‖ / c) ^ 2) = 1 := by
    rw [LorentzGroup.γ, div_pow, Real.sq_sqrt h0.le, one_pow, one_div_mul_cancel h0.ne']
  rw [← sq_eq_sq₀ (s.lorentzFactor_pos c _).le hγ, lorentzFactor_sq, relativisticMomentum,
    norm_smul, Real.norm_of_nonneg (mul_nonneg hγ hm.le)]
  have h1 : (LorentzGroup.γ (‖v‖ / c) * s.mass * ‖v‖) ^ 2 / (s.mass * c) ^ 2 =
      LorentzGroup.γ (‖v‖ / c) ^ 2 * (‖v‖ / c) ^ 2 := by
    field_simp
  rw [h1]
  linarith

/-- The velocity that belongs to the momentum `γ m v` is `v`, if the speed is less than the speed of
light. -/
lemma relativisticVelocity_relativisticMomentum {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < c) :
    s.relativisticVelocity c (s.relativisticMomentum c v) = v := by
  have hγ : LorentzGroup.γ (‖v‖ / c) ≠ 0 := by
    rw [← s.lorentzFactor_relativisticMomentum c hv]
    exact s.lorentzFactor_ne_zero c _
  rw [relativisticVelocity, lorentzFactor_relativisticMomentum _ _ hv, relativisticMomentum,
    inv_smul_smul₀ (mul_ne_zero hγ s.mass_ne_zero)]

/-- For speeds less than the speed of light momentum and velocity determine each other. -/
lemma relativisticVelocity_eq_iff {p v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < c) :
    s.relativisticVelocity c p = v ↔ p = s.relativisticMomentum c v := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    exact s.relativisticVelocity_relativisticMomentum c hv

/-!

## D. The kinetic energy

-/

/-- The relativistic kinetic energy `(γ - 1) m c²` of a particle of rest mass `m` with the momentum
`p` and the Lorentz factor `γ`. -/
noncomputable def relativisticKineticEnergy (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (s.lorentzFactor c p - 1) * (s.mass * c ^ 2)

/-- The relativistic kinetic energy is not negative. -/
lemma relativisticKineticEnergy_nonneg (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ s.relativisticKineticEnergy c p :=
  mul_nonneg (sub_nonneg.mpr (s.one_le_lorentzFactor c p))
    (mul_nonneg s.mass_nonneg (sq_nonneg _))

/-- Two momenta give the same kinetic energy if and only if they have the same magnitude. -/
lemma relativisticKineticEnergy_eq_iff (p p' : EuclideanSpace ℝ (Fin 3)) :
    s.relativisticKineticEnergy c p = s.relativisticKineticEnergy c p' ↔ ‖p‖ = ‖p'‖ := by
  have h : s.mass * (c : ℝ) ^ 2 ≠ 0 := (mul_pos s.mass_pos (pow_pos c.pos 2)).ne'
  rw [relativisticKineticEnergy, relativisticKineticEnergy, mul_left_inj' h, sub_left_inj,
    lorentzFactor_eq_iff]

/-- The relation `(γ m c²)² = (‖p‖ c)² + (m c²)²` between energy and momentum. -/
lemma lorentzFactor_mul_restEnergy_sq (p : EuclideanSpace ℝ (Fin 3)) :
    (s.lorentzFactor c p * (s.mass * c ^ 2)) ^ 2 = (‖p‖ * c) ^ 2 + (s.mass * c ^ 2) ^ 2 := by
  have hm := s.mass_pos
  have hc := c.pos
  rw [mul_pow, lorentzFactor_sq]
  field_simp
  ring

/-- The kinetic energy is `‖p‖² / ((γ + 1) m)`. For `γ` close to one this is the nonrelativistic
value `‖p‖² / (2 m)`. -/
lemma relativisticKineticEnergy_eq_div (p : EuclideanSpace ℝ (Fin 3)) :
    s.relativisticKineticEnergy c p = ‖p‖ ^ 2 / ((s.lorentzFactor c p + 1) * s.mass) := by
  have hm := s.mass_pos
  have hc := c.pos
  have hg := s.lorentzFactor_pos c p
  have hp : ‖p‖ ^ 2 = (s.lorentzFactor c p ^ 2 - 1) * (s.mass * c) ^ 2 := by
    rw [lorentzFactor_sq]
    field_simp
    ring
  rw [hp, relativisticKineticEnergy]
  field_simp
  ring

/-!

## E. The rate of change of the kinetic energy

-/

variable {s c} {p : Time → EuclideanSpace ℝ (Fin 3)}

/-- The Lorentz factor is a differentiable function of time if the momentum is. -/
lemma differentiable_lorentzFactor (hp : Differentiable ℝ p) :
    Differentiable ℝ fun t => s.lorentzFactor c (p t) := by
  have h : Differentiable ℝ fun t => 1 + ‖p t‖ ^ 2 * ((s.mass * c) ^ 2)⁻¹ :=
    ((hp.norm_sq ℝ).mul_const _).const_add 1
  simp only [← div_eq_mul_inv] at h
  exact h.sqrt fun t => by positivity

/-- The Lorentz factor changes at the rate `⟪dp/dt, v⟫ / (m c²)`, where `v` is the velocity. -/
lemma deriv_lorentzFactor {t : Time} (hp : DifferentiableAt ℝ p t) :
    ∂ₜ (fun t => s.lorentzFactor c (p t)) t =
      ⟪∂ₜ p t, s.relativisticVelocity c (p t)⟫_ℝ / (s.mass * c ^ 2) := by
  have hm := s.mass_pos
  have hc := c.pos
  have hg := s.lorentzFactor_pos c (p t)
  have hd := (((hp.hasFDerivAt.norm_sq).mul_const (((s.mass * c) ^ 2)⁻¹)).const_add 1).sqrt
    (by positivity)
  simp only [← div_eq_mul_inv] at hd
  rw [Time.deriv_eq]
  simp only [lorentzFactor] at hg ⊢
  rw [hd.fderiv]
  simp only [relativisticVelocity, lorentzFactor, real_inner_smul_right, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, ← Time.deriv_eq,
    real_inner_comm (∂ₜ p t), nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- The rate of change `⟪dp/dt, v⟫ / (m c²)` of the Lorentz factor for a momentum that depends on a
real variable. -/
lemma hasDerivAt_lorentzFactor {p : ℝ → EuclideanSpace ℝ (Fin 3)} {p' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun t => s.lorentzFactor c (p t))
      (⟪p', s.relativisticVelocity c (p t)⟫_ℝ / (s.mass * c ^ 2)) t := by
  have hm := s.mass_pos
  have hc := c.pos
  have hg := s.lorentzFactor_pos c (p t)
  have h1 : HasDerivAt (fun t => ‖p t‖ ^ 2) (2 * ⟪p t, p'⟫_ℝ) t := hp.norm_sq
  have h2 : HasDerivAt (fun t => 1 + ‖p t‖ ^ 2 / (s.mass * c) ^ 2)
      (2 * ⟪p t, p'⟫_ℝ / (s.mass * c) ^ 2) t := (h1.div_const _).const_add 1
  have hd := h2.sqrt (by positivity)
  refine hd.congr_deriv ?_
  change _ / (2 * s.lorentzFactor c (p t)) = _
  rw [relativisticVelocity, real_inner_smul_right, real_inner_comm p']
  field_simp

/-- The relativistic kinetic energy is a differentiable function of time if the momentum is. -/
lemma differentiable_relativisticKineticEnergy (hp : Differentiable ℝ p) :
    Differentiable ℝ fun t => s.relativisticKineticEnergy c (p t) :=
  ((differentiable_lorentzFactor hp).sub_const 1).mul_const _

/-- The relativistic kinetic energy changes at the rate `⟪dp/dt, v⟫`, the scalar product of the rate
of change of the momentum with the velocity. -/
lemma deriv_relativisticKineticEnergy (hp : Differentiable ℝ p) (t : Time) :
    ∂ₜ (fun t => s.relativisticKineticEnergy c (p t)) t =
      ⟪∂ₜ p t, s.relativisticVelocity c (p t)⟫_ℝ := by
  have hg := differentiable_lorentzFactor (s := s) (c := c) hp
  have hne : s.mass * (c : ℝ) ^ 2 ≠ 0 := (mul_pos s.mass_pos (pow_pos c.pos 2)).ne'
  simp only [relativisticKineticEnergy]
  rw [Time.deriv_mul_const _ _ ((hg t).sub_const 1), Time.deriv_eq, fderiv_sub_const,
    ← Time.deriv_eq, deriv_lorentzFactor (hp t), div_mul_cancel₀ _ hne]

end ChargedParticle

end ClassicalMechanics
