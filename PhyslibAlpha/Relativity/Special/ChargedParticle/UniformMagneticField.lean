/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import PhyslibAlpha.Relativity.Special.ChargedParticle.EquationOfMotion
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.UniformMagneticField
/-!

# Relativistic gyration

The motion of a relativistic charged particle in a uniform magnetic field.

## i. Overview

In a magnetic field without an electric field the Lorentz factor `γ` of a particle is constant. The
momentum is then `γ m v` with a constant factor, and the trajectory is that of a nonrelativistic
particle with the mass `γ m` and the same charge. This holds in every magnetic field.

In a uniform magnetic field the particle therefore moves on a helix with the gyrofrequency `Ω / γ`,
where `Ω = q B / m` is formed with the rest mass. The period is larger than in nonrelativistic
mechanics by the factor `γ`. The gyroradius is `‖p_⊥‖ / (|q| |B|)`, where `p_⊥` is the part of the
momentum perpendicular to the field.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.withRelativisticMass` : The particle with the mass `γ m` and
  the same charge.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.isTrajectory_withRelativisticMass` :
  A relativistic trajectory in a magnetic field is a nonrelativistic trajectory for the mass `γ m`.
- `ClassicalMechanics.ChargedParticle.isRelativisticTrajectory_of_withRelativisticMass` : The
  converse.
- `ClassicalMechanics.ChargedParticle.gyrofrequency_withRelativisticMass` : The gyrofrequency is
  `Ω / γ`.
- `ClassicalMechanics.ChargedParticle.gyroradius_withRelativisticMass` : The gyroradius in terms of
  the momentum.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.eq_uniformFieldPosition` : The
  position as a function of time.
- `ClassicalMechanics.ChargedParticle.IsRelativisticTrajectory.momentum_eq_cos_sin` : The
  momentum as a function of time.

## iii. Table of contents

- A. The particle with the mass `γ m`
- B. Trajectories in a magnetic field
- C. The gyrofrequency, the period and the gyroradius
- D. The explicit solution in a uniform magnetic field

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 12.2, equations
  (12.38) and (12.39) on page 585 for the gyrofrequency, and page 586 for the gyroradius. Gaussian
  units are used there. [ref: jackson_1999]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 46](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=47),
  which is page 47 of the PDF, for the relativistic gyroradius in Gaussian units.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (c : SpeedOfLight)

/-!

## A. The particle with the mass `γ m`

-/

/-- The particle with the relativistic mass `γ m` and the charge of the particle `s`, where `γ` is
the Lorentz factor at the momentum `p₀` and `m` the rest mass. In a magnetic field `γ` is constant,
and the relativistic motion is the nonrelativistic motion of this particle. -/
noncomputable def withRelativisticMass (p₀ : EuclideanSpace ℝ (Fin 3)) : ChargedParticle where
  mass := s.lorentzFactor c p₀ * s.mass
  charge := s.charge
  mass_pos := mul_pos (s.lorentzFactor_pos c p₀) s.mass_pos

/-- The mass of the particle with the relativistic mass is `γ m`. -/
@[simp]
lemma withRelativisticMass_mass (p₀ : EuclideanSpace ℝ (Fin 3)) :
    (s.withRelativisticMass c p₀).mass = s.lorentzFactor c p₀ * s.mass := rfl

/-- The particle with the relativistic mass has the charge of the particle `s`. -/
@[simp]
lemma withRelativisticMass_charge (p₀ : EuclideanSpace ℝ (Fin 3)) :
    (s.withRelativisticMass c p₀).charge = s.charge := rfl

/-- The Lorentz force depends on the charge but not on the mass. -/
@[simp]
lemma lorentzForce_withRelativisticMass (p₀ : EuclideanSpace ℝ (Fin 3)) (E : ElectricField)
    (B : MagneticField) : (s.withRelativisticMass c p₀).lorentzForce E B = s.lorentzForce E B := rfl

/-!

## B. Trajectories in a magnetic field

-/

variable {s c} {x : Time → Space} {p : Time → EuclideanSpace ℝ (Fin 3)}

/-- The momentum along a relativistic trajectory in a magnetic field without an electric field is
the velocity times the constant `γ m`. -/
lemma IsRelativisticTrajectory.momentum_eq_smul_derivVec {B : MagneticField}
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t₀ t : Time) :
    p t = (s.lorentzFactor c (p t₀) * s.mass) • ∂ₜᵥ x t := by
  rw [h.velocity_eq, h.lorentzFactor_conserved t₀ t,
    lorentzFactor_mul_mass_smul_relativisticVelocity]

/-- A relativistic trajectory in a magnetic field without an electric field is a nonrelativistic
trajectory of a particle with the mass `γ m`. -/
lemma IsRelativisticTrajectory.isTrajectory_withRelativisticMass {B : MagneticField}
    (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x p) (t₀ : Time) :
    (s.withRelativisticMass c (p t₀)).IsTrajectory (s.lorentzForce 0 B) x := by
  have hM := (s.withRelativisticMass c (p t₀)).mass_ne_zero
  have hv : ∂ₜᵥ x = fun t => (s.withRelativisticMass c (p t₀)).mass⁻¹ • p t := by
    funext t
    exact (eq_inv_smul_iff₀ hM).mpr (h.momentum_eq_smul_derivVec t₀ t).symm
  refine ⟨h.differentiable_position, ?_, fun t => ?_⟩
  · rw [hv]
    exact h.differentiable_momentum.fun_const_smul _
  · rw [← h.newton_second_law]
    conv_lhs => rw [hv]
    rw [Time.deriv_smul _ _ h.differentiable_momentum, smul_inv_smul₀ hM]

/-- A nonrelativistic trajectory in a magnetic field of a particle with the mass `γ m` is a
relativistic trajectory, if `γ` is the Lorentz factor at a momentum `p₀` and the velocity at one
time is that of a particle with the momentum `p₀`. -/
lemma isRelativisticTrajectory_of_withRelativisticMass {B : MagneticField}
    {p₀ : EuclideanSpace ℝ (Fin 3)} {t₀ : Time}
    (h : (s.withRelativisticMass c p₀).IsTrajectory (s.lorentzForce 0 B) x)
    (hv : ∂ₜᵥ x t₀ = s.relativisticVelocity c p₀) :
    s.IsRelativisticTrajectory c (s.lorentzForce 0 B) x
      fun t => (s.lorentzFactor c p₀ * s.mass) • ∂ₜᵥ x t := by
  have hM := (s.withRelativisticMass c p₀).mass_ne_zero
  have hspeed (t : Time) : ‖∂ₜᵥ x t‖ = ‖s.relativisticVelocity c p₀‖ := by
    rw [← hv]
    exact (isTrajectory_lorentzForce_iff.mp h).norm_velocity_conserved t t₀
  have hγ (t : Time) :
      s.lorentzFactor c ((s.lorentzFactor c p₀ * s.mass) • ∂ₜᵥ x t) = s.lorentzFactor c p₀ := by
    rw [lorentzFactor_eq_iff, norm_smul, hspeed, ← norm_smul,
      lorentzFactor_mul_mass_smul_relativisticVelocity]
  refine ⟨h.differentiable_position, h.differentiable_velocity.fun_const_smul _, fun t => ?_,
    fun t => ?_⟩
  · rw [relativisticVelocity, hγ]
    exact (inv_smul_smul₀ hM _).symm
  · rw [Time.deriv_smul _ _ h.differentiable_velocity]
    exact h.newton_second_law t

/-!

## C. The gyrofrequency, the period and the gyroradius

-/

/-- The gyrofrequency of a relativistic particle is `Ω / γ`, where `Ω = q B / m` is formed with the
rest mass. -/
lemma gyrofrequency_withRelativisticMass (p₀ : EuclideanSpace ℝ (Fin 3)) (B : ℝ) :
    (s.withRelativisticMass c p₀).gyrofrequency B = s.gyrofrequency B / s.lorentzFactor c p₀ := by
  rw [gyrofrequency_eq, gyrofrequency_eq, withRelativisticMass_mass, withRelativisticMass_charge,
    div_div, mul_comm s.mass]

/-- The gyroperiod of a relativistic particle is larger by the factor `γ` than that formed with the
rest mass. -/
lemma gyroperiod_withRelativisticMass (p₀ : EuclideanSpace ℝ (Fin 3)) (B : ℝ) :
    (s.withRelativisticMass c p₀).gyroperiod B = s.lorentzFactor c p₀ * s.gyroperiod B := by
  rw [gyroperiod_eq, gyroperiod_eq, gyrofrequency_withRelativisticMass, abs_div,
    abs_of_pos (s.lorentzFactor_pos c p₀), div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- The gyroradius of a relativistic particle with the momentum `p₀` is `‖p_⊥‖ / (|q| |B|)`, where
`p_⊥` is the part of the momentum perpendicular to the direction `b` of the magnetic field. -/
lemma gyroradius_withRelativisticMass (p₀ b : EuclideanSpace ℝ (Fin 3)) (B : ℝ) :
    (s.withRelativisticMass c p₀).gyroradius B
        ‖s.relativisticVelocity c p₀ - ⟪s.relativisticVelocity c p₀, b⟫_ℝ • b‖ =
      ‖p₀ - ⟪p₀, b⟫_ℝ • b‖ / (|s.charge| * |B|) := by
  have hM := (s.withRelativisticMass c p₀).mass_pos
  have hp : p₀ - ⟪p₀, b⟫_ℝ • b = (s.withRelativisticMass c p₀).mass •
      (s.relativisticVelocity c p₀ - ⟪s.relativisticVelocity c p₀, b⟫_ℝ • b) := by
    rw [smul_sub, smul_smul, ← real_inner_smul_left]
    rw [withRelativisticMass_mass, lorentzFactor_mul_mass_smul_relativisticVelocity]
  rw [gyroradius_eq_mass_mul_div, hp, norm_smul, Real.norm_of_nonneg hM.le,
    withRelativisticMass_charge]

/-!

## D. The explicit solution in a uniform magnetic field

-/

variable {b : EuclideanSpace ℝ (Fin 3)} {B : ℝ}

/-- Every relativistic trajectory in a uniform magnetic field is the helix of a nonrelativistic
particle with the mass `γ m`, determined by the position and the momentum at time zero. -/
lemma IsRelativisticTrajectory.eq_uniformFieldPosition (hb : ‖b‖ = 1) (hq : s.charge ≠ 0)
    (hB : B ≠ 0) (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 fun _ _ => B • b) x p) :
    x = (s.withRelativisticMass c (p 0)).uniformFieldPosition 0 b B (x 0)
      (s.relativisticVelocity c (p 0)) := by
  have h1 := h.isTrajectory_withRelativisticMass 0
  rw [← lorentzForce_withRelativisticMass s c (p 0), lorentzForce_zero_eq_uniformFieldForce] at h1
  rw [← h.velocity_eq]
  exact h1.eq_uniformFieldPosition hb hq hB

/-- The helix of a particle with the mass `γ m` is a relativistic trajectory in a uniform magnetic
field, for every position `x₀` and momentum `p₀` at time zero. -/
lemma uniformFieldPosition_isRelativisticTrajectory (hb : ‖b‖ = 1) (hq : s.charge ≠ 0)
    (hB : B ≠ 0) (x₀ : Space) (p₀ : EuclideanSpace ℝ (Fin 3)) :
    s.IsRelativisticTrajectory c (s.lorentzForce 0 fun _ _ => B • b)
      ((s.withRelativisticMass c p₀).uniformFieldPosition 0 b B x₀ (s.relativisticVelocity c p₀))
      fun t => (s.lorentzFactor c p₀ * s.mass) • (s.withRelativisticMass c p₀).uniformFieldVelocity
        0 b B (s.relativisticVelocity c p₀) t.val := by
  have hvel := derivVec_uniformFieldPosition (s := s.withRelativisticMass c p₀) (G := 0) (b := b)
    hq hB x₀ (s.relativisticVelocity c p₀)
  have h := uniformFieldPosition_isTrajectory (s := s.withRelativisticMass c p₀) (G := 0) hb hq hB
    x₀ (s.relativisticVelocity c p₀)
  rw [← lorentzForce_zero_eq_uniformFieldForce, lorentzForce_withRelativisticMass] at h
  have h1 := isRelativisticTrajectory_of_withRelativisticMass (t₀ := 0) h (by simp [hvel])
  simpa only [hvel] using h1

/-- In a uniform magnetic field the part of the momentum along the field is constant, and the
perpendicular part rotates about the field through the angle `-Ω t / γ`. -/
lemma IsRelativisticTrajectory.momentum_eq_cos_sin (hb : ‖b‖ = 1) (hq : s.charge ≠ 0)
    (hB : B ≠ 0) (h : s.IsRelativisticTrajectory c (s.lorentzForce 0 fun _ _ => B • b) x p)
    (t : Time) :
    p t = ⟪p 0, b⟫_ℝ • b +
      (Real.cos (s.gyrofrequency B / s.lorentzFactor c (p 0) * t.val) • (p 0 - ⟪p 0, b⟫_ℝ • b) +
        Real.sin (s.gyrofrequency B / s.lorentzFactor c (p 0) * t.val) • (p 0 ⨯ₑ₃ b)) := by
  set M := s.lorentzFactor c (p 0) * s.mass
  set v₀ := s.relativisticVelocity c (p 0) with hv₀
  have hp : p 0 = M • v₀ := (s.lorentzFactor_mul_mass_smul_relativisticVelocity c (p 0)).symm
  have hv : ∂ₜᵥ x t = (s.withRelativisticMass c (p 0)).uniformFieldVelocity 0 b B v₀ t.val := by
    have hx := h.eq_uniformFieldPosition hb hq hB
    have hd := derivVec_uniformFieldPosition (s := s.withRelativisticMass c (p 0)) (G := 0) (b := b)
      hq hB (x 0) v₀
    rw [← hx] at hd
    exact congrFun hd t
  rw [h.momentum_eq_smul_derivVec 0 t, hv, uniformFieldVelocity, gyrationVelocity,
    driftVelocity_zero, gyrofrequency_withRelativisticMass, sub_zero, add_zero, inner_zero_left,
    zero_div, zero_mul, add_zero, cross_sub_left, cross_smul_left, cross_self_eq_zero, smul_zero,
    sub_zero]
  have h1 : ⟪p 0, b⟫_ℝ = M * ⟪v₀, b⟫_ℝ := by
    rw [← real_inner_smul_left, ← hp]
  have h2 : p 0 ⨯ₑ₃ b = M • (v₀ ⨯ₑ₃ b) := by
    rw [← cross_smul_left, ← hp]
  have h3 : p 0 - (M * ⟪v₀, b⟫_ℝ) • b = M • (v₀ - ⟪v₀, b⟫_ℝ • b) := by
    rw [smul_sub, smul_smul, ← hp]
  rw [h1, h2, h3]
  module

end ChargedParticle

end ClassicalMechanics
