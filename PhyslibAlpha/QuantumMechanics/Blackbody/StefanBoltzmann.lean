/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import PhyslibAlpha.Mathematics.SpecialFunctions.BoseEinsteinIntegral
public import Physlib.QuantumMechanics.Blackbody.PlancksLaw
/-!

# The Stefan–Boltzmann law

## i. Overview

A hot body radiates at all frequencies. Adding up Planck's law over the frequencies gives the
total radiance of a black body, which grows as the fourth power of the temperature:

  `∫ B_ν(T) dν = 2 π⁴ (k_B T)⁴ / (15 h³ c²)`.

Each unit of area of the body radiates into the half space above it. A direction at angle `θ` from
the normal sees the area foreshortened by `cos θ`, and the integral of `cos θ` over the half space
is `π`. So the power radiated per unit area is `σ T⁴`, the Stefan–Boltzmann law, with

  `σ = 2 π⁵ k_B⁴ / (15 h³ c²)`.

The law was known from experiment before Planck's law, which explains it and gives the value of `σ`
in terms of the constants of nature. The classical Rayleigh–Jeans law `BlackBody.rayleighJeans`
grows as the square of the frequency, so its total over all frequencies is infinite. This is the
ultraviolet catastrophe, which is not formalised here.

## ii. Key results

- `BlackBody.totalRadiance`, `BlackBody.totalRadiance_eq`: the radiance summed over frequencies.
- `BlackBody.emissivePower`: the power radiated per unit area.
- `BlackBody.stefanBoltzmannConstant`: `σ = 2 π⁵ k_B⁴ / (15 h³ c²)`.
- `BlackBody.emissivePower_eq`: the Stefan–Boltzmann law, `σ T⁴`.

## iii. Table of contents

- A. The total radiance
- B. The Stefan–Boltzmann law

## iv. References

* David Tong, *Lectures on Statistical Physics*, Section 3.2 (Photons: Blackbody Radiation):
  https://www.damtp.cam.ac.uk/user/tong/statphys/three.pdf [ref: tong_statphys_quantum_gases]

-/

@[expose] public section

namespace BlackBody

open MeasureTheory Real Constants Set

/-!

## A. The total radiance

-/

/-- The radiance of a black body summed over all frequencies: the power radiated per unit area
  normal to the beam and per unit solid angle. -/
noncomputable def totalRadiance (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant) : ℝ :=
  ∫ ν in Ioi (0 : ℝ), B.spectralRadiance c kB ⟨ν.toNNReal⟩

/-- The total radiance of a black body is `2 π⁴ (k_B T)⁴ / (15 h³ c²)`. -/
lemma totalRadiance_eq (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant) :
    B.totalRadiance c kB =
      2 * π ^ 4 * ((kB : ℝ) * B.T) ^ 4 / (15 * (h : ℝ) ^ 3 * (c : ℝ) ^ 2) := by
  have h0 : (0 : ℝ) ≤ (B.T : ℝ) := NNReal.coe_nonneg _
  rcases h0.eq_or_lt with hT | hT
  · simp [totalRadiance, spectralRadiance, ← hT]
  have hh := h_pos
  have hc := c.val_pos
  have hk := kB.val_pos
  have hb : 0 < (h : ℝ) / ((kB : ℝ) * B.T) := by positivity
  have hcongr : EqOn (fun ν : ℝ => B.spectralRadiance c kB ⟨ν.toNNReal⟩)
      (fun ν : ℝ => 2 * ((kB : ℝ) * B.T) ^ 3 / ((h : ℝ) ^ 2 * (c : ℝ) ^ 2) *
        ((h / ((kB : ℝ) * B.T) * ν) ^ 3 / (exp (h / ((kB : ℝ) * B.T) * ν) - 1))) (Ioi 0) := by
    intro ν (hν : 0 < ν)
    have he : exp (h * ν / ((kB : ℝ) * B.T)) - 1 ≠ 0 :=
      (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
    simp only [spectralRadiance, Real.toNNReal_pos.mpr hν, ite_true, Real.coe_toNNReal ν hν.le]
    rw [div_mul_eq_mul_div (h : ℝ)]
    field_simp
  rw [totalRadiance, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => x ^ 3 / (exp x - 1)) 0 hb, mul_zero,
    integral_pow_three_div_exp_sub_one, smul_eq_mul]
  field_simp

/-!

## B. The Stefan–Boltzmann law

-/

/-- The power which a black body radiates per unit area of its surface, its emissive power. It
  is the integral of the radiance over the directions of the half space above the surface, at angle
  `θ` from the normal, with the factor `cos θ` by which the area is foreshortened. -/
noncomputable def emissivePower (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant) : ℝ :=
  ∫ _φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π / 2, B.totalRadiance c kB * cos θ * sin θ

/-- The emissive power is `π` times the total radiance, because a black body looks equally bright
  from all directions. -/
lemma emissivePower_eq_pi_mul (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant) :
    B.emissivePower c kB = π * B.totalRadiance c kB := by
  have h1 : ∫ θ in (0 : ℝ)..π / 2, B.totalRadiance c kB * cos θ * sin θ =
      B.totalRadiance c kB / 2 := by
    simp only [mul_assoc, mul_comm (cos _), intervalIntegral.integral_const_mul,
      integral_sin_mul_cos₁, sin_pi_div_two, sin_zero]
    ring
  rw [emissivePower, h1, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The Stefan–Boltzmann constant `σ = 2 π⁵ k_B⁴ / (15 h³ c²)`. -/
noncomputable def stefanBoltzmannConstant (c : SpeedOfLight) (kB : BoltzmannConstant) : ℝ :=
  2 * π ^ 5 * (kB : ℝ) ^ 4 / (15 * (h : ℝ) ^ 3 * (c : ℝ) ^ 2)

/-- The Stefan–Boltzmann law: a black body at temperature `T` radiates the power `σ T⁴` per unit
  area. -/
lemma emissivePower_eq (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant) :
    B.emissivePower c kB = stefanBoltzmannConstant c kB * (B.T : ℝ) ^ 4 := by
  rw [emissivePower_eq_pi_mul, B.totalRadiance_eq c kB, stefanBoltzmannConstant]
  ring

end BlackBody
