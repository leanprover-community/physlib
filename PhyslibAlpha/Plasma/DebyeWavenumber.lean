/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.Electromagnetism.PointParticle.ScreenedPotential.Basic
public import PhyslibAlpha.Plasma.DebyeLength
public import Physlib.Units.WithDim.Basic
/-!

# The Debye wavenumber

The screening of a charge by several species of charged particles, or Debye shielding.

## i. Overview

A charge in a plasma attracts particles of the opposite charge and repels the others. The cloud that
forms around it screens its electric field at large distances. All species that can move take part
in this, each with its own temperature.

The species `i` has the Debye length `λ_i`. In thermal equilibrium in the electrostatic potential
`φ` its charge density is `PlasmaSpecies.equilibriumChargeDensity`. The induced charge density is
the difference from the charge density without the potential. For a small potential it is
`-ε₀ k_D² φ`, where the Debye wavenumber `k_D` of the plasma is given by `k_D² = ∑ i, 1 / λ_i²`. The
error of this linear response is of second order in the ratios of the potential energies to the
thermal energies. The approximation fails close to a point charge, where the potential is unbounded.

In a medium with this linear response the potential of a point charge `Q` is the screened potential
`Electromagnetism.screenedPotential` with the wavenumber `k_D`, according to
`Electromagnetism.screenedPotentialDistribution_equation`. The total induced charge is then `-Q`, so
that the plasma compensates the charge completely.

## ii. Key results

- `PlasmaSpecies.debyeWavenumber` : The Debye wavenumber of a plasma with several species.
- `PlasmaSpecies.inducedChargeDensity` : The charge density that a potential induces.
- `PlasmaSpecies.hasDerivAt_inducedChargeDensity` : The linear response to a potential.
- `PlasmaSpecies.abs_inducedChargeDensity_add_le` : The error of the linear response.
- `PlasmaSpecies.integral_linear_inducedChargeDensity` : The total induced charge is the opposite of
  the point charge.

## iii. Table of contents

- A. The Debye wavenumber
- B. The linear response
- C. The total induced charge
- D. Dimensional correctness

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, Wiley, 1983, Section 1.2 on pages 2 and 3:
  the densities in equilibrium (1.2), the linear response of electrons and ions with different
  temperatures (1.3), their total Debye length (1.5), the shielded potential (1.8), and the exercise
  on the net charge of the shielding cloud, in Gaussian units. [ref: nicholson_1983]
* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 2.2, equations (2.2.4), (2.2.5) and (2.2.9) on page 7, for the
  linear response of one species and the Debye–Hückel potential. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace PlasmaSpecies

open Electromagnetism MeasureTheory

variable {ι : Type*} [Fintype ι] (S : ι → PlasmaSpecies) (𝓕 : FreeSpace) (kB : BoltzmannConstant)
  (T : ι → Temperature)

/-!

## A. The Debye wavenumber

-/

/-- The Debye wavenumber of a plasma. Its square is the sum of the inverse squared Debye lengths of
the species `S i` at the temperatures `T i`. The formula is meant for positive temperatures, and a
species at zero temperature contributes zero to it. -/
noncomputable def debyeWavenumber : ℝ := √(∑ i, 1 / (S i).debyeLength 𝓕 kB (T i) ^ 2)

/-- The squared Debye wavenumber is the sum of the inverse squared Debye lengths of the species. -/
lemma debyeWavenumber_sq :
    debyeWavenumber S 𝓕 kB T ^ 2 = ∑ i, 1 / (S i).debyeLength 𝓕 kB (T i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

/-- The Debye wavenumber of a plasma at positive temperatures is positive. -/
lemma debyeWavenumber_pos [Nonempty ι] (hT : ∀ i, 0 < (T i : ℝ)) :
    0 < debyeWavenumber S 𝓕 kB T :=
  Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ =>
    one_div_pos.mpr (pow_pos ((S i).debyeLength_pos 𝓕 kB (T i) (hT i)) 2)) Finset.univ_nonempty)

/-- The Debye wavenumber of a single species is the inverse of its Debye length. -/
lemma debyeWavenumber_unique [Unique ι] :
    debyeWavenumber S 𝓕 kB T = 1 / (S default).debyeLength 𝓕 kB (T default) := by
  rw [debyeWavenumber, Fintype.sum_unique, ← one_div_pow, Real.sqrt_sq]
  exact one_div_nonneg.mpr (Real.sqrt_nonneg _)

/-!

## B. The linear response

-/

/-- The charge density that the electrostatic potential `φ` induces in a plasma in thermal
equilibrium. It is the difference from the charge density at zero potential, which a fixed
background may neutralize. -/
noncomputable def inducedChargeDensity (φ : ℝ) : ℝ :=
  ∑ i, ((S i).equilibriumChargeDensity kB (T i) φ - (S i).equilibriumChargeDensity kB (T i) 0)

/-- The charge density induced by a small electrostatic potential is the opposite of the potential
times the vacuum permittivity and the squared Debye wavenumber. -/
lemma hasDerivAt_inducedChargeDensity (hT : ∀ i, 0 < (T i : ℝ)) :
    HasDerivAt (inducedChargeDensity S kB T) (-(𝓕.ε₀ * debyeWavenumber S 𝓕 kB T ^ 2)) 0 := by
  refine (HasDerivAt.fun_sum fun i _ =>
    ((S i).hasDerivAt_equilibriumChargeDensity 𝓕 kB (T i) (hT i)).sub_const _).congr_deriv ?_
  simp only [debyeWavenumber_sq, Finset.mul_sum, Finset.sum_neg_distrib, one_div_pow]

/-- The induced charge density differs from the linear response by a term of second order in the
ratios of the potential energies to the thermal energies, if no ratio exceeds one. -/
lemma abs_inducedChargeDensity_add_le {φ : ℝ}
    (hφ : ∀ i, |(S i).charge * φ / (kB * T i)| ≤ 1) :
    |inducedChargeDensity S kB T φ + 𝓕.ε₀ * debyeWavenumber S 𝓕 kB T ^ 2 * φ| ≤
      ∑ i, |(S i).charge| * (S i).numberDensity * ((S i).charge * φ / (kB * T i)) ^ 2 := by
  have hsum : inducedChargeDensity S kB T φ + 𝓕.ε₀ * debyeWavenumber S 𝓕 kB T ^ 2 * φ =
      ∑ i, (S i).charge * (S i).numberDensity * (Real.exp (-((S i).charge * φ / (kB * T i))) - 1 -
        -((S i).charge * φ / (kB * T i))) := by
    rw [inducedChargeDensity, debyeWavenumber_sq, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : 𝓕.ε₀ * (1 / (S i).debyeLength 𝓕 kB (T i) ^ 2) * φ =
        (S i).charge * (S i).numberDensity * ((S i).charge * φ / (kB * T i)) := by
      rw [debyeLength_sq, one_div_div, mul_div_assoc', mul_div_mul_left _ _ 𝓕.ε₀_ne_zero]
      ring
    rw [h, equilibriumChargeDensity, equilibriumChargeDensity, mul_zero, neg_zero, zero_div,
      Real.exp_zero, neg_div]
    ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_pos (S i).numberDensity_pos]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (S i).numberDensity_pos.le)
  rw [← neg_sq ((S i).charge * φ / (kB * T i))]
  exact Real.abs_exp_sub_one_sub_id_le ((abs_neg _).trans_le (hφ i))

/-!

## C. The total induced charge

-/

/-- In the linear response a plasma surrounds a point charge with an induced charge that compensates
it exactly. -/
lemma integral_linear_inducedChargeDensity [Nonempty ι] (hT : ∀ i, 0 < (T i : ℝ)) (Q : ℝ) :
    ∫ x : Space, -(𝓕.ε₀ * debyeWavenumber S 𝓕 kB T ^ 2) *
      screenedPotential 𝓕 Q (debyeWavenumber S 𝓕 kB T) ‖x‖ = -Q := by
  have hk := debyeWavenumber_pos S 𝓕 kB T hT
  have hε := 𝓕.ε₀_ne_zero
  rw [integral_const_mul, integral_screenedPotential hk]
  field_simp

/-!

## D. Dimensional correctness

-/

open Dimension WithDim

/-- The formula `k_D² = n₁ q₁² / (ε₀ k_B T₁) + n₂ q₂² / (ε₀ k_B T₂)` that `debyeWavenumber_sq` and
`debyeLength_sq` give for two species, for quantities that carry their dimensions. -/
def DebyeWavenumberSqEq (k : WithDim L𝓭⁻¹ ℝ)
    (ε₀ : WithDim (C𝓭 ^ 2 * T𝓭 ^ 2 * M𝓭⁻¹ * L𝓭⁻¹ ^ 3) ℝ)
    (kB : WithDim (M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * Θ𝓭⁻¹) ℝ) (T₁ T₂ : WithDim Θ𝓭 ℝ)
    (n₁ n₂ : WithDim (L𝓭⁻¹ ^ 3) ℝ) (q₁ q₂ : WithDim C𝓭 ℝ) : Prop :=
  k * k = cast (n₁ * (q₁ * q₁) / (ε₀ * (kB * T₁))) + cast (n₂ * (q₂ * q₂) / (ε₀ * (kB * T₂)))

/-- The formula for the squared Debye wavenumber of two species is dimensionally correct. -/
lemma debyeWavenumberSqEq_isDimensionallyCorrect : IsDimensionallyCorrect DebyeWavenumberSqEq := by
  simp [funext_iff, DebyeWavenumberSqEq, ← LinearUnitDependent.scaleUnit_add]

end PlasmaSpecies
