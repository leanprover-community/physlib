/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Energy
public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
/-!

# Distributions of charged particles that depend on the energy

Velocity distributions that are a function of the particle energy in an electric potential.

## i. Overview

In a static electric potential `φ` the energy `m |v|² / 2 + q φ` of a charged particle is conserved.
A stationary distribution function can therefore be a function `G` of this energy.

If `G` decreases with energy, there are fewer particles where their potential energy is higher. The
charge density is then lower where the potential is higher, for either sign of the charge.

In thermal equilibrium `G` is an exponential function. The velocity distribution at each position is
then a Maxwellian, and the density is proportional to `exp (-q φ / (k_B T))`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.velocityDistributionOfEnergy` : The velocity
  distribution at a position if the distribution function depends only on the energy.
- `ClassicalMechanics.ChargedParticle.charge_mul_density_velocityDistributionOfEnergy_lt` : The
  charge density is lower where the potential is higher, if the distribution function decreases with
  energy.
- `ClassicalMechanics.ChargedParticle.density_velocityDistributionOfEnergy_exp` : The density in
  thermal equilibrium.

## iii. Table of contents

- A. The distribution
- B. The density as a function of the potential
- C. Thermal equilibrium

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 5.3, Solutions Based on Constants of the Motion, which starts on
  page 155, equation (5.3.3) on page 156, for stationary distribution functions.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle

open MeasureTheory KineticTheory KineticTheory.VelocityDistribution

/-!

## A. The distribution

-/

variable (S : ChargedParticle)

/-- The velocity distribution `v ↦ G (m |v|² / 2 + q φ(x))` at the position `x` in the electric
potential `φ`, if the distribution function is the function `G` of the energy of the particle. -/
noncomputable def velocityDistributionOfEnergy (G : ℝ → ℝ) (φ : Space → ℝ) (x : Space) :
    VelocityDistribution :=
  fun v => G (S.energy φ x v)

/-!

## B. The density as a function of the potential

-/

variable {S} {G : ℝ → ℝ} {φ : Space → ℝ} {x y : Space}

/-- If the distribution function decreases with energy, the density of the particles is lower where
their potential energy is higher. -/
lemma density_velocityDistributionOfEnergy_lt (hG : StrictAnti G)
    (hx : Integrable (S.velocityDistributionOfEnergy G φ x))
    (hy : Integrable (S.velocityDistributionOfEnergy G φ y))
    (h : S.potentialEnergy φ x < S.potentialEnergy φ y) :
    density (S.velocityDistributionOfEnergy G φ y) <
      density (S.velocityDistributionOfEnergy G φ x) := by
  have hlt (v : EuclideanSpace ℝ (Fin 3)) :
      S.velocityDistributionOfEnergy G φ y v < S.velocityDistributionOfEnergy G φ x v :=
    hG (add_lt_add_right h _)
  have hsupp : (Function.support fun v =>
      S.velocityDistributionOfEnergy G φ x v - S.velocityDistributionOfEnergy G φ y v) = Set.univ :=
    Set.eq_univ_of_forall fun v => (sub_pos.mpr (hlt v)).ne'
  rw [← sub_pos, density, density, ← integral_sub hx hy,
    integral_pos_iff_support_of_nonneg (fun v => (sub_pos.mpr (hlt v)).le) (hx.sub hy), hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-- If the distribution function decreases with energy, the charge density of the particles is lower
where the electric potential is higher. -/
lemma charge_mul_density_velocityDistributionOfEnergy_lt (hq : S.charge ≠ 0) (hG : StrictAnti G)
    (hx : Integrable (S.velocityDistributionOfEnergy G φ x))
    (hy : Integrable (S.velocityDistributionOfEnergy G φ y))
    (h : φ x < φ y) : S.charge * density (S.velocityDistributionOfEnergy G φ y) <
      S.charge * density (S.velocityDistributionOfEnergy G φ x) := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · exact mul_lt_mul_of_neg_left
      (density_velocityDistributionOfEnergy_lt hG hy hx (mul_lt_mul_of_neg_left h hq)) hq
  · exact mul_lt_mul_of_pos_left
      (density_velocityDistributionOfEnergy_lt hG hx hy (mul_lt_mul_of_pos_left h hq)) hq

/-!

## C. Thermal equilibrium

-/

variable (S) (kB : BoltzmannConstant) {T : Temperature}

/-- In thermal equilibrium the velocity distribution of charged particles at each position is a
Maxwellian. -/
lemma velocityDistributionOfEnergy_exp_eq_maxwellian (hT : 0 < (T : ℝ)) (n : ℝ) (φ : Space → ℝ)
    (x : Space) :
    S.velocityDistributionOfEnergy (fun ε => n / (√Real.pi * thermalSpeed S.mass kB T) ^ 3 *
      Real.exp (-ε / (kB * T))) φ x =
    maxwellian S.mass kB T (n * Real.exp (-(S.charge * φ x) / (kB * T))) 0 := by
  funext v
  have hk : (kB : ℝ) * T ≠ 0 := (mul_pos kB.val_pos hT).ne'
  have hm := S.mass_ne_zero
  have he : -S.energy φ x v / (kB * T) =
      -(S.charge * φ x) / (kB * T) + -(‖v - 0‖ ^ 2 / thermalSpeed S.mass kB T ^ 2) := by
    rw [thermalSpeed_sq S.mass_pos, energy, kineticEnergy, potentialEnergy, sub_zero]
    field_simp
    ring
  rw [velocityDistributionOfEnergy, maxwellian_apply, he, Real.exp_add]
  ring

/-- In thermal equilibrium the density of charged particles depends exponentially on their potential
energy. -/
lemma density_velocityDistributionOfEnergy_exp (hT : 0 < (T : ℝ)) (n : ℝ) (φ : Space → ℝ)
    (x : Space) : density (S.velocityDistributionOfEnergy
      (fun ε => n / (√Real.pi * thermalSpeed S.mass kB T) ^ 3 * Real.exp (-ε / (kB * T))) φ x) =
        n * Real.exp (-(S.charge * φ x) / (kB * T)) := by
  rw [velocityDistributionOfEnergy_exp_eq_maxwellian S kB hT, density_maxwellian S.mass_pos kB hT]

end ClassicalMechanics.ChargedParticle
