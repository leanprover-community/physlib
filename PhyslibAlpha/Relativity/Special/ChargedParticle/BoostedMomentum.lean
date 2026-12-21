/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Relativity.Special.ChargedParticle.Momentum
/-!

# The momentum of a particle boosted along a direction

The momentum and the Lorentz factor of a particle in terms of its velocity along a direction and its
transverse momentum.

## i. Overview

Let `b` be a unit vector, for example the direction of a magnetic field, and let a particle have the
velocity `w` along `b`. In the frame that moves with the velocity `w b` the particle has only a
momentum `p'` perpendicular to `b`. The boosted momentum is the momentum of the particle in the
laboratory frame. A boost along `b` does not change the momentum perpendicular to `b`.

Let `Γ = (1 - w² / c²)^(-1/2)` be the Lorentz factor of the boost. In the laboratory frame the
Lorentz factor of the particle is the product of `Γ` and the Lorentz factor that belongs to `p'`.
The transverse velocity is smaller than in the moving frame by the factor `Γ`. Every momentum is the
boosted momentum of its transverse part, with the velocity of the particle along `b`.

The declarations are in the namespace `ClassicalMechanics.ChargedParticle` of the particle. Two
facts about the Lorentz factor `LorentzGroup.γ` of a boost are in the namespace `LorentzGroup`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.boostedMomentum` : The momentum in the laboratory frame.
- `ClassicalMechanics.ChargedParticle.lorentzFactor_boostedMomentum` : The Lorentz factor is a
  product.
- `ClassicalMechanics.ChargedParticle.relativisticVelocity_boostedMomentum` : The velocity in the
  laboratory frame.
- `ClassicalMechanics.ChargedParticle.lorentzFactor_eq_mul` : The Lorentz factor of every momentum
  is such a product.
- `ClassicalMechanics.ChargedParticle.boostedMomentum_eq` : Every momentum is a boosted momentum.

## iii. Table of contents

- A. The Lorentz factor for the velocity along a direction
- B. The boosted momentum
- C. The decomposition of a momentum

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 11.4, equation
  (11.31) on page 531 for the transformation of velocities. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace

namespace ChargedParticle

variable {s : ChargedParticle} {c : SpeedOfLight} {b : EuclideanSpace ℝ (Fin 3)} {w : ℝ}

/-!

## A. The Lorentz factor for the velocity along a direction

-/

/-- A speed `|w|` less than the speed of light `c` is less than one in units of `c`. -/
lemma _root_.SpeedOfLight.abs_div_lt_one (hw : |w| < c) : |w / c| < 1 := by
  rw [abs_div, abs_of_pos c.pos, div_lt_one c.pos]
  exact hw

/-- The relation `γ(β)² (1 - β²) = 1` for the Lorentz factor `γ(β) = (1 - β²)^(-1/2)` of a speed
`|β| < 1` in units of the speed of light. -/
lemma _root_.LorentzGroup.γ_sq_mul_one_sub {β : ℝ} (hβ : |β| < 1) :
    LorentzGroup.γ β ^ 2 * (1 - β ^ 2) = 1 := by
  rw [LorentzGroup.γ_sq _ hβ, one_div_mul_cancel (LorentzGroup.γ_det_not_zero _ hβ)]

/-- The Lorentz factor `γ(β)` is positive for a speed `|β| < 1` in units of the speed of light. -/
lemma _root_.LorentzGroup.γ_pos {β : ℝ} (hβ : |β| < 1) : 0 < LorentzGroup.γ β := by
  have h : β ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hβ
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr h))

/-- The component of the velocity of a particle along a unit vector is less than the speed of
light. -/
lemma abs_inner_relativisticVelocity_lt (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    |⟪s.relativisticVelocity c p, b⟫_ℝ| < c := by
  refine (abs_real_inner_le_norm _ _).trans_lt ?_
  rw [hb, mul_one]
  exact s.norm_relativisticVelocity_lt c p

/-!

## B. The boosted momentum

-/

variable (s c b) in
/-- The boosted momentum `m w Γ γ(p') b + p'`: the momentum in the laboratory frame of a particle
that has the momentum `p'` in the frame with the velocity `w b`. Here `Γ` is the Lorentz factor of
the boost and `γ(p')` that of the particle in the moving frame. It is used for `p'` perpendicular to
the unit vector `b`. -/
noncomputable def boostedMomentum (w : ℝ) (p' : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (s.mass * w * (LorentzGroup.γ (w / c) * s.lorentzFactor c p')) • b + p'

/-- The Lorentz factor in the laboratory frame is `Γ γ(p')`. -/
lemma lorentzFactor_boostedMomentum (hb : ‖b‖ = 1) (hw : |w| < c)
    {p' : EuclideanSpace ℝ (Fin 3)} (hp : ⟪p', b⟫_ℝ = 0) :
    s.lorentzFactor c (s.boostedMomentum c b w p') =
      LorentzGroup.γ (w / c) * s.lorentzFactor c p' := by
  have hm := s.mass_pos
  have hc := c.pos
  have hG := LorentzGroup.γ_sq_mul_one_sub (SpeedOfLight.abs_div_lt_one hw)
  have hg := s.lorentzFactor_sq c p'
  rw [← sq_eq_sq₀ (s.lorentzFactor_pos c _).le
    (mul_pos (LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw)) (s.lorentzFactor_pos c p')).le,
    lorentzFactor_sq, boostedMomentum,
    norm_add_sq_real, real_inner_smul_left, real_inner_comm, hp, norm_smul, hb, mul_one,
    Real.norm_eq_abs, sq_abs, mul_zero, mul_zero, add_zero]
  set G := LorentzGroup.γ (w / c)
  set g := s.lorentzFactor c p'
  have h1 : ((s.mass * w * (G * g)) ^ 2 + ‖p'‖ ^ 2) / (s.mass * c) ^ 2 =
      (w / c) ^ 2 * (G * g) ^ 2 + ‖p'‖ ^ 2 / (s.mass * c) ^ 2 := by field_simp
  rw [h1]
  linear_combination -g ^ 2 * hG - hg

/-- The velocity in the laboratory frame has the component `w` along `b`. The transverse velocity is
smaller than in the moving frame by the factor `Γ`. -/
lemma relativisticVelocity_boostedMomentum (hb : ‖b‖ = 1) (hw : |w| < c)
    {p' : EuclideanSpace ℝ (Fin 3)} (hp : ⟪p', b⟫_ℝ = 0) :
    s.relativisticVelocity c (s.boostedMomentum c b w p') =
      w • b + (LorentzGroup.γ (w / c))⁻¹ • s.relativisticVelocity c p' := by
  have hm := s.mass_pos
  have hG := LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw)
  have hg := s.lorentzFactor_pos c p'
  rw [relativisticVelocity, lorentzFactor_boostedMomentum hb hw hp, boostedMomentum, smul_add,
    smul_smul, relativisticVelocity, smul_smul]
  congr 2 <;> field_simp

/-!

## C. The decomposition of a momentum

-/

/-- The Lorentz factor of a particle is the product of the Lorentz factor `Γ` for its velocity along
the unit vector `b` and the Lorentz factor that belongs to its transverse momentum. -/
lemma lorentzFactor_eq_mul (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzFactor c p = LorentzGroup.γ (⟪s.relativisticVelocity c p, b⟫_ℝ / c) *
      s.lorentzFactor c (p - ⟪p, b⟫_ℝ • b) := by
  have hm := s.mass_pos
  have hc := c.pos
  have hw := abs_inner_relativisticVelocity_lt (s := s) (c := c) hb p
  have hG := LorentzGroup.γ_sq_mul_one_sub (SpeedOfLight.abs_div_lt_one hw)
  have hg := s.lorentzFactor_pos c p
  have hn : ‖p - ⟪p, b⟫_ℝ • b‖ ^ 2 = ‖p‖ ^ 2 - ⟪p, b⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hb, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hp : ⟪s.relativisticVelocity c p, b⟫_ℝ = ⟪p, b⟫_ℝ / (s.lorentzFactor c p * s.mass) := by
    rw [relativisticVelocity, real_inner_smul_left, inv_mul_eq_div]
  have h1 : s.lorentzFactor c (p - ⟪p, b⟫_ℝ • b) ^ 2 =
      s.lorentzFactor c p ^ 2 * (1 - (⟪s.relativisticVelocity c p, b⟫_ℝ / c) ^ 2) := by
    have h2 : s.lorentzFactor c p ^ 2 * (⟪s.relativisticVelocity c p, b⟫_ℝ / c) ^ 2 =
        ⟪p, b⟫_ℝ ^ 2 / (s.mass * c) ^ 2 := by
      rw [hp]
      field_simp
    rw [mul_sub, h2, lorentzFactor_sq, lorentzFactor_sq, hn]
    ring
  rw [← sq_eq_sq₀ hg.le (mul_pos (LorentzGroup.γ_pos (SpeedOfLight.abs_div_lt_one hw))
    (s.lorentzFactor_pos c _)).le, mul_pow, h1]
  linear_combination -s.lorentzFactor c p ^ 2 * hG

/-- The Lorentz factor for the velocity along a direction is at most the Lorentz factor of the
particle. -/
lemma γ_le_lorentzFactor (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    LorentzGroup.γ (⟪s.relativisticVelocity c p, b⟫_ℝ / c) ≤ s.lorentzFactor c p := by
  rw [lorentzFactor_eq_mul hb p]
  exact le_mul_of_one_le_right (LorentzGroup.γ_pos
    (SpeedOfLight.abs_div_lt_one (abs_inner_relativisticVelocity_lt hb p))).le
    (s.one_le_lorentzFactor c _)

/-- Each momentum is the boost, with the velocity of the particle along the unit vector `b`, of its
transverse part. -/
lemma boostedMomentum_eq (hb : ‖b‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    s.boostedMomentum c b ⟪s.relativisticVelocity c p, b⟫_ℝ (p - ⟪p, b⟫_ℝ • b) = p := by
  have h : s.mass * ⟪s.relativisticVelocity c p, b⟫_ℝ * s.lorentzFactor c p = ⟪p, b⟫_ℝ := by
    conv_rhs => rw [← s.lorentzFactor_mul_mass_smul_relativisticVelocity c p, real_inner_smul_left]
    ring
  rw [boostedMomentum, ← lorentzFactor_eq_mul hb, h, add_sub_cancel]

end ChargedParticle

end ClassicalMechanics
