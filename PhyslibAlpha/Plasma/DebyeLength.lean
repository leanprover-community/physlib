/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhyslibAlpha.KineticTheory.VelocityDistributionOfEnergy
public import PhyslibAlpha.Plasma.PlasmaFrequency
public import Physlib.Units.WithDim.Basic
/-!

# The Debye length

The distance over which the charged particles of a plasma screen an electric charge.

## i. Overview

Particles of charge `q` and number density `n` at the temperature `T`, in a fixed neutralizing
background, screen the potential of an electric charge over the Debye length `√(ε₀ k_B T / (n
q²))`. A particle that moves with the root mean square `√(k_B T / m)` of one velocity component
travels this distance in the inverse of the plasma frequency. The Debye length itself does not
depend on the mass.

In thermal equilibrium the density of the particles in an electrostatic potential `φ` is
`n exp (-q φ / (k_B T))`. For a small potential the charge density changes by `-ε₀ φ / λ_D²`, where
`λ_D` is the Debye length. This is the response of the medium that is assumed for
`Electromagnetism.screenedPotential`, with the screening wavenumber `1 / λ_D`.

This module defines the Debye length of a `PlasmaSpecies`, relates it to the plasma frequency and
shows the response to a small potential. The equilibrium density is that of a distribution function
which is an exponential function of the energy.

## ii. Key results

- `PlasmaSpecies.debyeLength` : The Debye length.
- `PlasmaSpecies.debyeLength_mul_plasmaFrequency` : The product of the Debye length and
  the plasma frequency is `KineticTheory.rmsVelocityComponent`.
- `PlasmaSpecies.equilibriumChargeDensity_eq_charge_mul_density` : The charge density in thermal
  equilibrium is that of a distribution function which is an exponential function of the energy.
- `PlasmaSpecies.equilibriumChargeDensity_strictAnti` : The charge density decreases with the
  potential.
- `PlasmaSpecies.hasDerivAt_equilibriumChargeDensity` : The response of the charge density to a
  small potential.

## iii. Table of contents

- A. The Debye length
- B. The relation to the plasma frequency
- C. The charge density in thermal equilibrium
- D. Dimensional correctness

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 2.2, equations (2.2.5) and (2.2.8) on page 7, for the linear
  response and the Debye length, and Section 2.3, equation (2.3.7) on page 11, for the product of
  the Debye length with the plasma frequency.
  [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 28, for the Debye length
  in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace PlasmaSpecies

open Electromagnetism KineticTheory

variable (S : PlasmaSpecies) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The Debye length

-/

/-- The Debye length `√(ε₀ k_B T / (n q²))` of a species with charge `q` and number density `n`
at the temperature `T`. -/
noncomputable def debyeLength : ℝ := √(𝓕.ε₀ * (kB * T) / (S.numberDensity * S.charge ^ 2))

/-- The square of the Debye length is proportional to the temperature, and inversely proportional to
the number density and the squared charge of the particles. -/
lemma debyeLength_sq :
    S.debyeLength 𝓕 kB T ^ 2 = 𝓕.ε₀ * (kB * T) / (S.numberDensity * S.charge ^ 2) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg 𝓕.ε₀_nonneg (mul_nonneg kB.val_nonneg T.val.2))
    S.numberDensity_mul_charge_sq_pos.le)

/-- The Debye length at positive temperature is positive. -/
lemma debyeLength_pos (hT : 0 < (T : ℝ)) : 0 < S.debyeLength 𝓕 kB T :=
  Real.sqrt_pos.mpr (div_pos (mul_pos 𝓕.ε₀_pos (mul_pos kB.val_pos hT))
    S.numberDensity_mul_charge_sq_pos)

/-- The Debye length does not depend on the sign of the charge. -/
@[simp]
lemma debyeLength_chargeConjugate :
    S.chargeConjugate.debyeLength 𝓕 kB T = S.debyeLength 𝓕 kB T := by
  simp [debyeLength]

/-!

## B. The relation to the plasma frequency

-/

/-- The Debye length times the plasma frequency is the root mean square of one component of the
thermal velocity. -/
lemma debyeLength_mul_plasmaFrequency :
    S.debyeLength 𝓕 kB T * S.plasmaFrequency 𝓕 = rmsVelocityComponent S.mass kB T := by
  have hT : 0 ≤ (kB : ℝ) * T := mul_nonneg kB.val_nonneg T.val.2
  have hε := 𝓕.ε₀_pos
  have hn := S.numberDensity_pos
  have hq := S.charge_ne_zero
  rw [debyeLength, plasmaFrequency, rmsVelocityComponent, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [S.mass_ne_zero]

/-!

## C. The charge density in thermal equilibrium

-/

/-- The charge density `q n exp (-q φ / (k_B T))` of a species in thermal equilibrium at the
temperature `T`, at a place where the electrostatic potential is `φ`. The number density `n` of the
species is that at zero potential. -/
noncomputable def equilibriumChargeDensity (φ : ℝ) : ℝ :=
  S.charge * (S.numberDensity * Real.exp (-(S.charge * φ) / (kB * T)))

/-- The charge density of a species in thermal equilibrium is that of a distribution function which
is an exponential function of the energy. -/
lemma equilibriumChargeDensity_eq_charge_mul_density (hT : 0 < (T : ℝ)) (φ : Space → ℝ)
    (x : Space) : S.equilibriumChargeDensity kB T (φ x) =
      S.charge * VelocityDistribution.density (S.velocityDistributionOfEnergy
        (fun ε => S.numberDensity / (√Real.pi * thermalSpeed S.mass kB T) ^ 3 *
          Real.exp (-ε / (kB * T))) φ x) := by
  rw [ClassicalMechanics.ChargedParticle.density_velocityDistributionOfEnergy_exp _ _ hT,
    equilibriumChargeDensity]

/-- In thermal equilibrium the charge density decreases with a small electrostatic potential at a
rate equal to the vacuum permittivity over the squared Debye length. -/
lemma hasDerivAt_equilibriumChargeDensity (hT : 0 < (T : ℝ)) :
    HasDerivAt (S.equilibriumChargeDensity kB T) (-(𝓕.ε₀ * (1 / S.debyeLength 𝓕 kB T) ^ 2)) 0 := by
  have hkT : (kB : ℝ) * T ≠ 0 := (mul_pos kB.val_pos hT).ne'
  have hε := 𝓕.ε₀_ne_zero
  have hn := S.numberDensity_pos.ne'
  have hq := S.charge_ne_zero
  have h : HasDerivAt (fun φ : ℝ => -(S.charge * φ) / (kB * T))
      (-(S.charge * 1) / (kB * T)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul S.charge).neg).div_const _
  refine ((h.exp.const_mul S.numberDensity).const_mul S.charge).congr_deriv ?_
  rw [div_pow, debyeLength_sq]
  simp only [mul_zero, neg_zero, zero_div, Real.exp_zero]
  field_simp

/-- The charge density of a species in thermal equilibrium decreases with the electric
potential. -/
lemma equilibriumChargeDensity_strictAnti (hT : 0 < (T : ℝ)) :
    StrictAnti (S.equilibriumChargeDensity kB T) := by
  intro φ₁ φ₂ h
  have hk : 0 < (kB : ℝ) * T := mul_pos kB.val_pos hT
  have hn := S.numberDensity_pos
  have key {a b : ℝ} (hab : a < b) : S.numberDensity * Real.exp (-b / (kB * T)) <
      S.numberDensity * Real.exp (-a / (kB * T)) := by gcongr
  rcases lt_or_gt_of_ne S.charge_ne_zero with hq | hq
  · exact mul_lt_mul_of_neg_left (key (mul_lt_mul_of_neg_left h hq)) hq
  · exact mul_lt_mul_of_pos_left (key (mul_lt_mul_of_pos_left h hq)) hq

/-!

## D. Dimensional correctness

-/

open Dimension WithDim

/-- The relation `λ_D² = ε₀ k_B T / (n q²)` of `debyeLength_sq`, for quantities that carry their
dimensions. -/
def DebyeLengthSqEq (l : WithDim L𝓭 ℝ) (ε₀ : WithDim (C𝓭 ^ 2 * T𝓭 ^ 2 * M𝓭⁻¹ * L𝓭⁻¹ ^ 3) ℝ)
    (kB : WithDim (M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * Θ𝓭⁻¹) ℝ) (T : WithDim Θ𝓭 ℝ)
    (n : WithDim (L𝓭⁻¹ ^ 3) ℝ) (q : WithDim C𝓭 ℝ) : Prop :=
  l * l = cast (ε₀ * (kB * T) / (n * (q * q)))

/-- The formula for the squared Debye length is dimensionally correct. -/
lemma debyeLengthSqEq_isDimensionallyCorrect : IsDimensionallyCorrect DebyeLengthSqEq := by
  simp [funext_iff, DebyeLengthSqEq]

end PlasmaSpecies
