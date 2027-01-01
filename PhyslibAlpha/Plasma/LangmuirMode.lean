/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import PhyslibAlpha.Plasma.DebyeLength
public import Physlib.Units.WithDim.Basic
/-!

# Langmuir waves

The dispersion relation of plasma oscillations in a warm plasma.

## i. Overview

When the electrons of a plasma are displaced, the electric field of the separated charges pulls them
back and they oscillate at the plasma frequency. The ions are too heavy to take part. In a warm
plasma the pressure of the electrons gives a second restoring force, which increases with the
wavenumber. The oscillation then becomes a wave that propagates, the Langmuir wave.

The particles of one species are described here as a fluid of number density `n`, mass `m` and
charge `q` at the temperature `T`, at rest in a fixed neutralizing background. The perturbations of
the density, the velocity and the electric field are longitudinal and proportional to
`exp (i (k x - ω t))`. The pressure responds adiabatically, so that its perturbation is `γ k_B T`
times that of the density. For `k ≠ 0` the linearized equations of continuity and momentum and
Gauss's law have a solution with an electric field exactly when `ω² = ω_p² + γ k² k_B T / m`, where
`ω_p` is the plasma frequency. This is the dispersion relation of Bohm and Gross. The frequency `ω`
may be complex, and for `γ ≥ 0` it is found to be real.

The linearized equations for the amplitudes are taken as the starting point, and their derivation
from the equations of a fluid is not given here. Kinetic theory gives the same relation with
`γ = 3` for small `k λ_D`, where `λ_D` is the Debye length, and it also gives Landau damping, which
is absent here.

## ii. Key results

- `PlasmaSpecies.LangmuirMode` : The amplitudes of a longitudinal wave in a warm plasma.
- `PlasmaSpecies.exists_langmuirMode_iff` : The dispersion relation of Langmuir waves.
- `PlasmaSpecies.exists_langmuirMode_iff_debyeLength` : The dispersion relation in terms of the
  Debye length.
- `PlasmaSpecies.LangmuirMode.im_frequency_eq_zero` : The frequency of a Langmuir wave is real.
- `PlasmaSpecies.exists_langmuirMode_zero_temperature_iff` : Cold particles oscillate at the plasma
  frequency.

## iii. Table of contents

- A. The linearized equations
- B. The dispersion relation
- C. Dimensional correctness

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 5.5: equations (5.5.9) to (5.5.11) on page 168 for the linearized
  equations, and equations (5.5.20) and (5.5.21) on page 170 for the dispersion relation.
  [ref: gurnett_bhattacharjee_2017]
* D. Bohm and E. P. Gross, Theory of plasma oscillations. A. Origin of medium-like behavior,
  Physical Review 75, 1851 (1949), for the dispersion relation. [ref: bohm_gross_1949a]
-/

@[expose] public section

namespace PlasmaSpecies

open Electromagnetism Complex

/-!

## A. The linearized equations

-/

/-- A Langmuir wave, given by amplitudes of the density, the velocity and the electric field that
satisfy the linearized equations of continuity and momentum and Gauss's law. The wave has the
wavenumber `k` and the frequency `ω`. The particles of the species `S` at the temperature `T` are at
rest in a fixed neutralizing background, and their pressure responds with the adiabatic index
`γ`. -/
structure LangmuirMode (S : PlasmaSpecies) (𝓕 : FreeSpace) (kB : BoltzmannConstant)
    (T : Temperature) (γ k : ℝ) (ω : ℂ) where
  /-- The amplitude of the number density. -/
  density : ℂ
  /-- The amplitude of the velocity along the direction of propagation. -/
  velocity : ℂ
  /-- The amplitude of the electric field along the direction of propagation. -/
  electricField : ℂ
  /-- The linearized equation of continuity. -/
  continuity : ω * density = k * S.numberDensity * velocity
  /-- The linearized equation of momentum, with the electric force and the pressure gradient. -/
  momentum : -I * ω * (S.mass * S.numberDensity * velocity) =
    S.charge * S.numberDensity * electricField - I * k * (γ * (kB * T : ℝ) * density)
  /-- Gauss's law. -/
  gauss : I * k * 𝓕.ε₀ * electricField = S.charge * density

/-!

## B. The dispersion relation

-/

variable (S : PlasmaSpecies) (𝓕 : FreeSpace) (kB : BoltzmannConstant) (T : Temperature)
  {γ k : ℝ} {ω : ℂ}

variable {S 𝓕 kB T} in
/-- A Langmuir wave with an electric field has a perturbation of the density. -/
lemma LangmuirMode.density_ne_zero (M : S.LangmuirMode 𝓕 kB T γ k ω) (hk : k ≠ 0)
    (hE : M.electricField ≠ 0) : M.density ≠ 0 := by
  intro h
  have hg := M.gauss
  rw [h, mul_zero] at hg
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk))
    (ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero)) hE hg

/-- A Langmuir wave exists exactly when its squared frequency is the squared plasma frequency plus a
term from the pressure that grows with the square of the wavenumber. -/
lemma exists_langmuirMode_iff (hk : k ≠ 0) :
    (∃ M : S.LangmuirMode 𝓕 kB T γ k ω, M.electricField ≠ 0) ↔
      ω ^ 2 = (S.plasmaFrequency 𝓕 ^ 2 + γ * k ^ 2 * (kB * T) / S.mass : ℝ) := by
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  have hm : (S.mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.mass_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hn : (S.numberDensity : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.numberDensity_pos.ne'
  have hq : (S.charge : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.charge_ne_zero
  have hrhs : ω ^ 2 = (S.plasmaFrequency 𝓕 ^ 2 + γ * k ^ 2 * (kB * T) / S.mass : ℝ) ↔
      ω ^ 2 * (S.mass * 𝓕.ε₀) =
        S.numberDensity * S.charge ^ 2 + γ * k ^ 2 * (kB * T : ℝ) * 𝓕.ε₀ := by
    rw [plasmaFrequency_sq, ← eq_div_iff (mul_ne_zero hm hε)]
    refine Eq.congr_right ?_
    push_cast
    field_simp
  rw [hrhs]
  constructor
  · rintro ⟨M, hE⟩
    refine mul_right_cancel₀ (M.density_ne_zero hk hE) ?_
    linear_combination S.mass * 𝓕.ε₀ * ω * M.continuity + I * k * 𝓕.ε₀ * M.momentum +
      S.charge * S.numberDensity * M.gauss +
      (k * 𝓕.ε₀ * ω * S.mass * S.numberDensity * M.velocity -
        k ^ 2 * 𝓕.ε₀ * γ * (kB * T : ℝ) * M.density) * I_sq
  · intro h
    refine ⟨⟨1, ω / (k * S.numberDensity), -I * (S.charge / (k * 𝓕.ε₀)), ?_, ?_, ?_⟩, ?_⟩
    · field_simp
    · field_simp
      linear_combination -h
    · field_simp
      linear_combination -I_sq
    · exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hq (mul_ne_zero hk' hε))

/-- The squared frequency of a Langmuir wave differs from the squared plasma frequency by a fraction
proportional to the squared product of the wavenumber and the Debye length. -/
lemma exists_langmuirMode_iff_debyeLength (hk : k ≠ 0) :
    (∃ M : S.LangmuirMode 𝓕 kB T γ k ω, M.electricField ≠ 0) ↔
      ω ^ 2 = (S.plasmaFrequency 𝓕 ^ 2 * (1 + γ * (k * S.debyeLength 𝓕 kB T) ^ 2) : ℝ) := by
  have hε := 𝓕.ε₀_ne_zero
  have hm := S.mass_ne_zero
  have hn := S.numberDensity_pos.ne'
  have hq := S.charge_ne_zero
  have h : S.plasmaFrequency 𝓕 ^ 2 * (1 + γ * (k * S.debyeLength 𝓕 kB T) ^ 2) =
      S.plasmaFrequency 𝓕 ^ 2 + γ * k ^ 2 * (kB * T) / S.mass := by
    rw [mul_pow, debyeLength_sq, plasmaFrequency_sq]
    field_simp
  rw [h, exists_langmuirMode_iff S 𝓕 kB T hk]

/-- Cold particles in a neutralizing background oscillate at the plasma frequency for every
wavenumber except zero. -/
lemma exists_langmuirMode_zero_temperature_iff (hk : k ≠ 0) :
    (∃ M : S.LangmuirMode 𝓕 kB 0 γ k ω, M.electricField ≠ 0) ↔
      ω = S.plasmaFrequency 𝓕 ∨ ω = -S.plasmaFrequency 𝓕 := by
  have h0 : ((0 : Temperature) : ℝ) = 0 := rfl
  rw [exists_langmuirMode_iff S 𝓕 kB 0 hk, h0, mul_zero, mul_zero, zero_div, add_zero, ofReal_pow,
    sq_eq_sq_iff_eq_or_eq_neg]

variable {S 𝓕 kB T} in
/-- The frequency of a Langmuir wave is real if the adiabatic index is not negative. -/
lemma LangmuirMode.im_frequency_eq_zero (M : S.LangmuirMode 𝓕 kB T γ k ω) (hγ : 0 ≤ γ) (hk : k ≠ 0)
    (hE : M.electricField ≠ 0) : ω.im = 0 := by
  have h := (exists_langmuirMode_iff S 𝓕 kB T hk).mp ⟨M, hE⟩
  have hr : 0 ≤ S.plasmaFrequency 𝓕 ^ 2 + γ * k ^ 2 * (kB * T) / S.mass :=
    add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg hγ (sq_nonneg k))
      (mul_nonneg kB.val_nonneg T.val.2)) S.mass_nonneg)
  rw [← Real.sq_sqrt hr, ofReal_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with h | h <;> simp [h]

/-!

## C. Dimensional correctness

-/

open Dimension WithDim

/-- The dispersion relation `ω² = ω_p² + γ k² k_B T / m` of `exists_langmuirMode_iff` at a real
frequency, for quantities that carry their dimensions. -/
def LangmuirDispersionEq (γ : ℝ) (ω ωp : WithDim T𝓭⁻¹ ℝ) (k : WithDim L𝓭⁻¹ ℝ)
    (kB : WithDim (M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * Θ𝓭⁻¹) ℝ) (T : WithDim Θ𝓭 ℝ) (m : WithDim M𝓭 ℝ) :
    Prop :=
  ω * ω = ωp * ωp + γ • cast (k * k * (kB * T) / m)

/-- The dispersion relation of Langmuir waves is dimensionally correct. -/
lemma langmuirDispersionEq_isDimensionallyCorrect (γ : ℝ) :
    IsDimensionallyCorrect (LangmuirDispersionEq γ) := by
  simp [funext_iff, LangmuirDispersionEq, ← LinearUnitDependent.scaleUnit_add,
    ← LinearUnitDependent.scaleUnit_smul]

end PlasmaSpecies
