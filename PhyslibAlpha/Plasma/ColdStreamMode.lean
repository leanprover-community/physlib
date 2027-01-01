/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import PhyslibAlpha.Plasma.PlasmaFrequency
public import Physlib.Units.WithDim.Basic
/-!

# Waves in cold streams and the two-stream instability

Longitudinal waves in cold streams of charged particles.

## i. Overview

When two beams of charged particles pass through each other, a small disturbance of their density
can grow at the expense of the kinetic energy of the beams. This is the two-stream instability. It
occurs without collisions, and only for waves that are long enough.

Several cold species stream here with the velocities `U i` along a common direction. The
perturbations of their densities and velocities and of the electric field are longitudinal and
proportional to `exp (i (k x - ω t))`. The linearized equations of continuity and momentum for each
stream and Gauss's law have a solution with an electric field exactly when
`1 = ∑ i, ω_p(i)² / (ω - k U i)²`, where `ω_p(i)` is the plasma frequency of the stream `i`. A wave
with an electric field is never in resonance with a stream, for which `ω = k U i`. The linearized
equations for the amplitudes are taken as the starting point. They are not relativistic, and their
derivation from the equations of a fluid is not given here.

For two streams of the same species with the velocities `U` and `-U` this relation is quadratic in
`ω²`. The square of the frequency is real, and a wave that grows in time exists exactly when
`0 < (k U)² < 2 ω_p²`, where `ω_p` is the plasma frequency of one of the streams.

The unperturbed state is assumed to be uniform and without an electric field. This requires that the
charges and the currents of the streams and of a possible fixed background add up to zero. The
dispersion relation does not depend on such a background.

## ii. Key results

- `PlasmaSpecies.ColdStreamMode` : The amplitudes of a longitudinal wave in cold streams.
- `PlasmaSpecies.exists_coldStreamMode_iff` : The dispersion relation for cold streams.
- `PlasmaSpecies.TwoStreamMode` : The amplitudes for two opposite streams of one species.
- `PlasmaSpecies.exists_twoStreamMode_iff` : The dispersion relation for two opposite streams.
- `PlasmaSpecies.exists_growing_twoStreamMode_iff` : The two-stream instability.

## iii. Table of contents

- A. The linearized equations
- B. The dispersion relation
- C. Two opposite streams
- D. Dimensional correctness

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 9.1.2: equation (9.1.29) on page 324 for the dispersion relation
  of cold beams, and equations (9.1.33) to (9.1.35) on pages 325 and 326 for two opposite beams and
  the critical wavenumber. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace PlasmaSpecies

open Electromagnetism Complex

/-!

## A. The linearized equations

-/

/-- A longitudinal wave in cold streams, given by amplitudes of the densities, the velocities and
the electric field that satisfy the linearized equations of continuity and momentum of each stream
and Gauss's law. The wave has the wavenumber `k` and the frequency `ω`, and the streams of the
species `S i` move with the velocities `U i` along the direction of propagation. -/
structure ColdStreamMode {ι : Type*} [Fintype ι] (𝓕 : FreeSpace) (S : ι → PlasmaSpecies) (U : ι → ℝ)
    (k : ℝ) (ω : ℂ) where
  /-- The amplitude of the number density of each stream. -/
  density : ι → ℂ
  /-- The amplitude of the velocity of each stream. -/
  velocity : ι → ℂ
  /-- The amplitude of the electric field along the direction of propagation. -/
  electricField : ℂ
  /-- The linearized equation of continuity of each stream. -/
  continuity : ∀ i, (ω - k * U i) * density i = k * (S i).numberDensity * velocity i
  /-- The linearized equation of momentum of each stream. -/
  momentum : ∀ i, -I * (ω - k * U i) * ((S i).mass * velocity i) = (S i).charge * electricField
  /-- Gauss's law. -/
  gauss : I * k * 𝓕.ε₀ * electricField = ∑ i, (S i).charge * density i

/-!

## B. The dispersion relation

-/

section Streams

variable {ι : Type*} [Fintype ι] {𝓕 : FreeSpace} {S : ι → PlasmaSpecies} {U : ι → ℝ} {k : ℝ} {ω : ℂ}

/-- A wave with an electric field is not in resonance with a stream. -/
lemma ColdStreamMode.sub_ne_zero (M : ColdStreamMode 𝓕 S U k ω) (hE : M.electricField ≠ 0)
    (i : ι) : ω - k * U i ≠ 0 := by
  intro h
  have hm := M.momentum i
  rw [h, mul_zero, zero_mul] at hm
  exact mul_ne_zero (ofReal_ne_zero.mpr (S i).charge_ne_zero) hE hm.symm

/-- The perturbed charge density of a cold stream is proportional to its squared plasma frequency
and to the electric field of the wave. -/
lemma ColdStreamMode.charge_mul_density (M : ColdStreamMode 𝓕 S U k ω) {i : ι}
    (hω : ω - k * U i ≠ 0) : (S i).charge * M.density i = I * k * 𝓕.ε₀ * M.electricField *
      (((S i).plasmaFrequency 𝓕 ^ 2 : ℝ) / (ω - k * U i) ^ 2) := by
  have hm : ((S i).mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr (S i).mass_ne_zero
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  rw [plasmaFrequency_sq]
  push_cast
  field_simp
  linear_combination (S i).charge * (S i).mass * (ω - k * U i) * M.continuity i +
    (S i).charge * k * (S i).numberDensity * I * M.momentum i +
    (S i).charge * k * (S i).numberDensity * (ω - k * U i) * (S i).mass * M.velocity i * I_sq

/-- A longitudinal wave with an electric field exists in cold streams exactly when it is not in
resonance with a stream and the squared plasma frequencies of the streams, each divided by the
squared frequency of the wave seen by the stream, add up to one. -/
lemma exists_coldStreamMode_iff (hk : k ≠ 0) :
    (∃ M : ColdStreamMode 𝓕 S U k ω, M.electricField ≠ 0) ↔ (∀ i, ω - k * U i ≠ 0) ∧
      1 = ∑ i, (((S i).plasmaFrequency 𝓕 ^ 2 : ℝ) : ℂ) / (ω - k * U i) ^ 2 := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hε : (𝓕.ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr 𝓕.ε₀_ne_zero
  constructor
  · rintro ⟨M, hE⟩
    refine ⟨M.sub_ne_zero hE, ?_⟩
    have hg := M.gauss
    simp only [M.charge_mul_density (M.sub_ne_zero hE _), ← Finset.mul_sum] at hg
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hk') hε) hE)
      ((mul_one _).trans hg)
  · rintro ⟨hω, hdisp⟩
    have hm (i : ι) : ((S i).mass : ℂ) ≠ 0 := ofReal_ne_zero.mpr (S i).mass_ne_zero
    refine ⟨⟨fun i => I * k * (S i).numberDensity * (S i).charge / ((S i).mass *
      (ω - k * U i) ^ 2), fun i => I * (S i).charge / ((S i).mass * (ω - k * U i)), 1,
      fun i => ?_, fun i => ?_, ?_⟩, one_ne_zero⟩
    · have := hm i
      have := hω i
      field_simp
    · have := hm i
      have := hω i
      field_simp
      linear_combination -(S i).charge * I_sq
    · rw [mul_one, ← mul_one (I * k * 𝓕.ε₀ : ℂ), hdisp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hm i
      have := hω i
      rw [plasmaFrequency_sq]
      push_cast
      field_simp

end Streams

/-!

## C. Two opposite streams

-/

/-- A longitudinal wave in two cold streams of the species `S` with the velocities `U` and `-U`. The
density of `S` is that of one stream. -/
abbrev TwoStreamMode (S : PlasmaSpecies) (𝓕 : FreeSpace) (U k : ℝ) (ω : ℂ) :=
  ColdStreamMode 𝓕 (fun _ : Fin 2 => S) ![U, -U] k ω

variable (S : PlasmaSpecies) (𝓕 : FreeSpace) {U k : ℝ} {ω : ℂ}

/-- Away from resonance the dispersion relation for two streams of one species with opposite
velocities is a quadratic equation for the squared frequency. -/
private lemma one_eq_sum_twoStream_iff (h₁ : ω - k * U ≠ 0) (h₂ : ω - k * (-U : ℝ) ≠ 0) :
    1 = ∑ i : Fin 2, ((S.plasmaFrequency 𝓕 ^ 2 : ℝ) : ℂ) / (ω - k * ((![U, -U] i : ℝ) : ℂ)) ^ 2 ↔
      (ω ^ 2 - (k * U) ^ 2) ^ 2 =
        2 * (S.plasmaFrequency 𝓕 ^ 2 : ℝ) * (ω ^ 2 + (k * U) ^ 2) := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_add_div _ _ (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂),
    eq_div_iff (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂))]
  push_cast
  constructor <;> intro h <;> linear_combination h

variable {S 𝓕} in
/-- The squared frequency of a longitudinal wave with an electric field in two streams of one
species with opposite velocities satisfies a quadratic equation. -/
lemma TwoStreamMode.dispersion (M : S.TwoStreamMode 𝓕 U k ω) (hk : k ≠ 0)
    (hE : M.electricField ≠ 0) : (ω ^ 2 - (k * U) ^ 2) ^ 2 =
      2 * (S.plasmaFrequency 𝓕 ^ 2 : ℝ) * (ω ^ 2 + (k * U) ^ 2) := by
  obtain ⟨hω, h⟩ := (exists_coldStreamMode_iff hk).mp ⟨M, hE⟩
  exact (one_eq_sum_twoStream_iff S 𝓕 (hω 0) (hω 1)).mp h

/-- A longitudinal wave with an electric field exists in two streams of one species with opposite
velocities exactly when its squared frequency satisfies a quadratic equation. -/
lemma exists_twoStreamMode_iff (hk : k ≠ 0) (hU : U ≠ 0) :
    (∃ M : S.TwoStreamMode 𝓕 U k ω, M.electricField ≠ 0) ↔
      (ω ^ 2 - (k * U) ^ 2) ^ 2 =
        2 * (S.plasmaFrequency 𝓕 ^ 2 : ℝ) * (ω ^ 2 + (k * U) ^ 2) := by
  refine ⟨fun ⟨M, hE⟩ => TwoStreamMode.dispersion M hk hE, fun h => ?_⟩
  have hW : ((S.plasmaFrequency 𝓕 ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_pos (S.plasmaFrequency_pos 𝓕) 2).ne'
  have hkU : ((k : ℂ) * U) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (ofReal_ne_zero.mpr hk) (ofReal_ne_zero.mpr hU))
  have hres : ω ^ 2 ≠ (k * U) ^ 2 := by
    intro h0
    rw [h0, sub_self, zero_pow two_ne_zero, ← two_mul] at h
    exact mul_ne_zero (mul_ne_zero two_ne_zero hW) (mul_ne_zero two_ne_zero hkU) h.symm
  have h₁ : ω - k * U ≠ 0 := fun h0 => hres (by rw [sub_eq_zero.mp h0])
  have h₂ : ω - k * (-U : ℝ) ≠ 0 := fun h0 => hres (by rw [sub_eq_zero.mp h0]; push_cast; ring)
  exact (exists_coldStreamMode_iff hk).mpr
    ⟨Fin.forall_fin_two.mpr ⟨h₁, h₂⟩, (one_eq_sum_twoStream_iff S 𝓕 h₁ h₂).mpr h⟩

variable {S 𝓕} in
/-- The squared frequency of every longitudinal wave with an electric field in two streams of one
species with opposite velocities is real. -/
lemma TwoStreamMode.im_sq_eq_zero (M : S.TwoStreamMode 𝓕 U k ω) (hk : k ≠ 0)
    (hE : M.electricField ≠ 0) : (ω ^ 2).im = 0 := by
  have h := TwoStreamMode.dispersion M hk hE
  have hW := pow_pos (S.plasmaFrequency_pos 𝓕) 2
  rw [← ofReal_mul k U, ← ofReal_pow (k * U)] at h
  set X := ω ^ 2
  set W := S.plasmaFrequency 𝓕 ^ 2
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq (X - _), add_re, sub_re, mul_re, ofReal_re, ofReal_im, add_im, sub_im, mul_im,
    re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero] at hre him
  by_contra hne
  have hX : X.re - (k * U) ^ 2 = W := by
    apply mul_right_cancel₀ hne
    linear_combination him / 2
  nlinarith [mul_self_pos.mpr hne, sq_nonneg (k * U)]

variable {S 𝓕} in
/-- A wave that grows in two streams of one species with opposite velocities does not
propagate. -/
lemma TwoStreamMode.re_eq_zero (M : S.TwoStreamMode 𝓕 U k ω) (hk : k ≠ 0)
    (hE : M.electricField ≠ 0) (hω : 0 < ω.im) : ω.re = 0 := by
  have h := TwoStreamMode.im_sq_eq_zero M hk hE
  rw [sq, mul_im] at h
  nlinarith

/-- Two opposite streams of one species are unstable exactly to waves whose squared wavenumber times
the squared velocity is positive and less than twice the squared plasma frequency of one stream. -/
lemma exists_growing_twoStreamMode_iff (hk : k ≠ 0) :
    (∃ ω : ℂ, 0 < ω.im ∧ ∃ M : S.TwoStreamMode 𝓕 U k ω, M.electricField ≠ 0) ↔
      0 < (k * U) ^ 2 ∧ (k * U) ^ 2 < 2 * S.plasmaFrequency 𝓕 ^ 2 := by
  have hW := pow_pos (S.plasmaFrequency_pos 𝓕) 2
  constructor
  · rintro ⟨ω, hω, M, hE⟩
    have h := TwoStreamMode.dispersion M hk hE
    have hre := TwoStreamMode.re_eq_zero M hk hE hω
    have hsq : ω ^ 2 = (-(ω.im ^ 2) : ℝ) := by apply Complex.ext <;> simp [sq, hre]
    rw [hsq] at h
    have hr : (-(ω.im ^ 2) - (k * U) ^ 2) ^ 2 =
        2 * S.plasmaFrequency 𝓕 ^ 2 * (-(ω.im ^ 2) + (k * U) ^ 2) := by exact_mod_cast h
    have hy : 0 < ω.im ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg (ω.im ^ 2 + (k * U) ^ 2), mul_pos hW hy]
  · rintro ⟨hkU, hlt⟩
    have hU : U ≠ 0 := by rintro rfl; simp at hkU
    set W := S.plasmaFrequency 𝓕 ^ 2
    set r := √(W ^ 2 + 4 * (k * U) ^ 2 * W) with hr
    have hr2 : r ^ 2 = W ^ 2 + 4 * (k * U) ^ 2 * W := Real.sq_sqrt (by positivity)
    have hg : 0 < r - (W + (k * U) ^ 2) := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
    refine ⟨√(r - (W + (k * U) ^ 2)) * I, by simpa using hg,
      (exists_twoStreamMode_iff S 𝓕 hk hU).mpr ?_⟩
    have hsq : (√(r - (W + (k * U) ^ 2)) * I : ℂ) ^ 2 = (-(r - (W + (k * U) ^ 2)) : ℝ) := by
      rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hg.le]
      push_cast
      ring
    rw [hsq]
    norm_cast
    linear_combination hr2

/-!

## D. Dimensional correctness

-/

open Dimension WithDim

/-- The limit `(k U)² = 2 ω_p²` of the unstable range in `exists_growing_twoStreamMode_iff`, for
quantities that carry their dimensions. -/
def TwoStreamLimitEq (k : WithDim L𝓭⁻¹ ℝ) (U : WithDim (L𝓭 * T𝓭⁻¹) ℝ) (ωp : WithDim T𝓭⁻¹ ℝ) :
    Prop :=
  cast (k * U * (k * U)) = (2 : ℝ) • (ωp * ωp)

/-- The limit of the unstable range for two opposite streams is dimensionally correct. -/
lemma twoStreamLimitEq_isDimensionallyCorrect : IsDimensionallyCorrect TwoStreamLimitEq := by
  simp [funext_iff, TwoStreamLimitEq, ← LinearUnitDependent.scaleUnit_smul]

end PlasmaSpecies
