/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import PhyslibAlpha.QFT.ConformalFieldTheory.TwistedFermion.SpectralZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
/-!

# Casimir energy of a twisted free Dirac fermion on a circle

Hurwitz-zeta regularized Casimir ground-state energy, exact symmetries, and twist-field scaling
dimension of a massless (1+1)-dimensional Dirac fermion on a spatial circle.

## i. Overview

Evaluating the analytically continued chiral spectral zeta function `chiralSpectralZeta` (defined
in `SpectralZeta.lean`) at `s = -1`, weighted by the fermionic zero-point sign from
`FieldStatistic.exchangeSign` (`-1`) and reduced Planck's constant `Constants.ℏ`, defines the
chiral Casimir energy `E_ch(c) = -(1/2) ℏ Re ζ_ch(c, -1)`. Because the opposite chirality swaps
particle and hole branches (`ν ↦ -ν`) and carries the same vacuum energy, the full Dirac Casimir
energy is `E_Dirac(c) = 2 E_ch(c)`.

For `|ν| ≤ 1/2`, evaluating `ζ(-1, 1/2 ± ν)` gives
`E_Dirac(c) = (2π ℏ c / L)(-1/12 + ν²) = (h c / L)(-1/12 + ν²)`. This reproduces the standard
central-charge `c_CFT = 1` Casimir energies `-π ℏ c / (6 L)` in the antiperiodic Neveu-Schwarz
sector (`ν = 0`) and `π ℏ c / (3 L)` in the periodic Ramond sector (`ν = 1/2`). Subtracting the
Neveu-Schwarz vacuum energy yields the shift `ΔE_Dirac(c) = (h c / L) ν²`, so the dimensionless
twist-field scaling dimension `Δ_ν = ΔE_Dirac(c) / (h c / L)` equals `ν²`, independently of the
circumference, the speed of light, and Planck's constant.

## ii. Key results

- `TwistedFermion.chiralCasimirEnergy`, `TwistedFermion.chiralCasimirEnergy_eq` : zeta-regularized
  chiral Casimir energy `(2π ℏ c / L)(-1/24 + ν² / 2)` on `|ν| ≤ 1/2`, with charge-conjugation
  symmetry, integer spectral-flow periodicity, and inverse-circumference scaling.
- `TwistedFermion.diracCasimirEnergy`, `TwistedFermion.diracCasimirEnergy_eq` : full Dirac
  Casimir energy `(2π ℏ c / L)(-1/12 + ν²)` on `|ν| ≤ 1/2`, with Neveu-Schwarz
  (`-π ℏ c / (6 L)`) and Ramond (`π ℏ c / (3 L)`) special cases.
- `TwistedFermion.casimirEnergyShift`, `TwistedFermion.casimirEnergyShift_eq` : Casimir energy
  shift `(h c / L) ν²` relative to the Neveu-Schwarz vacuum.
- `TwistedFermion.twistScalingDimension`, `TwistedFermion.twistScalingDimension_eq` : the
  dimensionless twist-field scaling dimension equals `ν²` for every circumference and speed of
  light.

## iii. Table of contents

- A. Chiral Casimir energy
- B. Dirac Casimir energy
- C. Twist-field Casimir energy shift and scaling dimension

## iv. References

* P. Ginsparg, *Applied Conformal Field Theory*, Les Houches Summer School 1988,
  Section 6 (https://arxiv.org/pdf/hep-th/9108028#page=71) and Section 7
  (https://arxiv.org/pdf/hep-th/9108028#page=80). [ref: ginsparg_1988_cft]
-/

@[expose] public section

namespace ConformalFieldTheory.TwistedFermion

noncomputable section

open Complex Real Constants

variable (F : TwistedFermion)

/-!

## A. Chiral Casimir energy

Evaluating the spectral zeta function at `s = -1`, weighted by the fermionic zero-point sign
from `FieldStatistic.exchangeSign` (`-1`) and reduced Planck's constant `ℏ`, defines the
symmetrically ordered Casimir ground-state energy `E_ch(c) = -(1/2) ℏ Re ζ_ch(c, -1)` of one
chiral component.

-/

/-- The Hurwitz-zeta regularized Casimir energy of one chiral component, with zero-point sign
determined by the fermionic field statistics `FieldStatistic.exchangeSign`:
`E_ch(c) = -(1/2) ℏ Re ζ_ch(c, -1)`. -/
def chiralCasimirEnergy (c : SpeedOfLight) : ℝ :=
  ((FieldStatistic.exchangeSign statistic statistic).re / 2) * (ℏ : ℝ) *
    (F.chiralSpectralZeta c (-1)).re

/-- Expanding the fermionic exchange sign gives `E_ch(c) = -(1/2) ℏ Re ζ_ch(c, -1)`. -/
lemma chiralCasimirEnergy_eq_neg_half (c : SpeedOfLight) :
    F.chiralCasimirEnergy c = -(1 / 2) * (ℏ : ℝ) * (F.chiralSpectralZeta c (-1)).re := by
  rw [chiralCasimirEnergy, statistic_exchangeSign, Complex.neg_re, Complex.one_re]
  ring

/-- The chiral Casimir energy is invariant under charge conjugation. -/
lemma chiralCasimirEnergy_chargeConjugate (c : SpeedOfLight) :
    F.chargeConjugate.chiralCasimirEnergy c = F.chiralCasimirEnergy c := by
  simp only [chiralCasimirEnergy_eq_neg_half, chiralSpectralZeta_chargeConjugate]

/-- The chiral Casimir energy is periodic under integer spectral-flow shifts of the twist. -/
lemma chiralCasimirEnergy_shiftTwist (c : SpeedOfLight) (m : ℤ) :
    (F.shiftTwist m).chiralCasimirEnergy c = F.chiralCasimirEnergy c := by
  simp only [chiralCasimirEnergy_eq_neg_half, chiralSpectralZeta_shiftTwist]

/-- Rescaling the circle circumference by a positive scale factor scales the chiral Casimir
energy by the inverse of that factor. -/
lemma chiralCasimirEnergy_scaleCircumference (c : SpeedOfLight) (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).chiralCasimirEnergy c =
      scale⁻¹ * F.chiralCasimirEnergy c := by
  simp only [chiralCasimirEnergy_eq_neg_half, chiralSpectralZeta_neg_one,
    scaleCircumference_circumference, scaleCircumference_twist, Complex.re_ofReal_mul]
  have hdiv : 2 * Real.pi * (c : ℝ) / (scale * F.circumference) =
      scale⁻¹ * (2 * Real.pi * (c : ℝ) / F.circumference) := by
    have hs0 : scale ≠ 0 := hscale.ne'
    have hL0 : F.circumference ≠ 0 := F.circumference_ne_zero
    field_simp [hs0, hL0]
  rw [hdiv]
  ring

/-- On the vacuum branch `|ν| ≤ 1/2`, the chiral Casimir energy evaluates to
`(2π ℏ c / L)(-1/24 + ν² / 2)`. -/
lemma chiralCasimirEnergy_eq (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.chiralCasimirEnergy c =
      (2 * Real.pi * (ℏ : ℝ) * (c : ℝ) / F.circumference) * (-(1 / 24) + F.twist ^ 2 / 2) := by
  have hb2 : Polynomial.bernoulli 2 =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ) := by
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
      Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one]
    norm_num
    ring
  have hbranch : ∀ x : ℝ, |x| ≤ 1 / 2 →
      HurwitzZeta.hurwitzZeta ((1 / 2 + x : ℝ) : UnitAddCircle) (-1) =
        ((1 / 24 - x ^ 2 / 2 : ℝ) : ℂ) := by
    intro x hx
    have hmem : (1 / 2 + x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have h := abs_le.mp hx
      constructor <;> linarith
    have h := HurwitzZeta.hurwitzZeta_neg_nat (k := 1) (by decide) hmem
    simp only [Nat.cast_one] at h
    rw [show (1 : ℕ) + 1 = 2 from rfl, hb2] at h
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_div₀, map_one,
      map_ofNat] at h
    rw [h]
    push_cast
    ring
  have hadd := hbranch F.twist hν
  have hsub : HurwitzZeta.hurwitzZeta ((1 / 2 - F.twist : ℝ) : UnitAddCircle) (-1) =
      ((1 / 24 - F.twist ^ 2 / 2 : ℝ) : ℂ) := by
    have h := hbranch (-F.twist) (by rwa [abs_neg])
    rw [show (1 / 2 + -F.twist : ℝ) = 1 / 2 - F.twist by ring, neg_sq] at h
    exact h
  rw [chiralCasimirEnergy_eq_neg_half, chiralSpectralZeta_neg_one, hadd, hsub,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Expressed in terms of the fundamental energy quantum `h c / L`, the chiral Casimir energy on
`|ν| ≤ 1/2` equals `(h c / L)(-1/24 + ν² / 2)`. -/
lemma chiralCasimirEnergy_eq_fundamentalEnergy_mul (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.chiralCasimirEnergy c = F.fundamentalEnergy c * (-(1 / 24) + F.twist ^ 2 / 2) := by
  rw [chiralCasimirEnergy_eq F c hν, fundamentalEnergy_eq_two_pi_hbar]

/-- In the Neveu-Schwarz (antiperiodic) sector, one chiral fermion has Casimir energy
`-π ℏ c / (12 L)`. -/
lemma chiralCasimirEnergy_neveuSchwarz (c : SpeedOfLight) (circumference : ℝ)
    (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).chiralCasimirEnergy c =
      -(Real.pi * (ℏ : ℝ) * (c : ℝ) / (12 * circumference)) := by
  have h0 : |(neveuSchwarz circumference hL).twist| ≤ 1 / 2 := by
    simp only [neveuSchwarz_twist, abs_zero]
    norm_num
  rw [chiralCasimirEnergy_eq _ c h0, neveuSchwarz_circumference, neveuSchwarz_twist]
  ring

/-- In the Ramond (periodic) sector, one chiral fermion has Casimir energy `π ℏ c / (6 L)`. -/
lemma chiralCasimirEnergy_ramond (c : SpeedOfLight) (circumference : ℝ)
    (hL : 0 < circumference) :
    (ramond circumference hL).chiralCasimirEnergy c =
      Real.pi * (ℏ : ℝ) * (c : ℝ) / (6 * circumference) := by
  have hhalf : |(ramond circumference hL).twist| ≤ 1 / 2 := by
    simp only [ramond_twist]
    norm_num
  rw [chiralCasimirEnergy_eq _ c hhalf, ramond_circumference, ramond_twist]
  ring

/-!

## B. Dirac Casimir energy

Combining the right-moving (`σ₃ = +1`) and left-moving (`σ₃ = -1`) chiralities gives the Casimir
ground-state energy `E_Dirac(c) = 2 E_ch(c)` of the full two-component massless Dirac fermion.

-/

/-- The Casimir ground-state energy of the full two-component massless Dirac fermion, combining
both chiralities: `E_Dirac(c) = 2 E_ch(c)`. -/
def diracCasimirEnergy (c : SpeedOfLight) : ℝ :=
  2 * F.chiralCasimirEnergy c

/-- The full Dirac Casimir energy is invariant under charge conjugation. -/
lemma diracCasimirEnergy_chargeConjugate (c : SpeedOfLight) :
    F.chargeConjugate.diracCasimirEnergy c = F.diracCasimirEnergy c := by
  simp only [diracCasimirEnergy, chiralCasimirEnergy_chargeConjugate]

/-- The Dirac Casimir energy is periodic under integer spectral-flow shifts of the twist. -/
lemma diracCasimirEnergy_shiftTwist (c : SpeedOfLight) (m : ℤ) :
    (F.shiftTwist m).diracCasimirEnergy c = F.diracCasimirEnergy c := by
  simp only [diracCasimirEnergy, chiralCasimirEnergy_shiftTwist]

/-- Rescaling the circle circumference by a positive scale factor scales the Dirac Casimir energy
by the inverse of that factor. -/
lemma diracCasimirEnergy_scaleCircumference (c : SpeedOfLight) (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).diracCasimirEnergy c =
      scale⁻¹ * F.diracCasimirEnergy c := by
  simp only [diracCasimirEnergy, chiralCasimirEnergy_scaleCircumference]
  ring

/-- On the vacuum branch `|ν| ≤ 1/2`, the full Dirac Casimir energy evaluates to
`(2π ℏ c / L)(-1/12 + ν²)`. -/
lemma diracCasimirEnergy_eq (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.diracCasimirEnergy c =
      (2 * Real.pi * (ℏ : ℝ) * (c : ℝ) / F.circumference) * (-(1 / 12) + F.twist ^ 2) := by
  rw [diracCasimirEnergy, chiralCasimirEnergy_eq F c hν]
  ring

/-- Expressed in terms of the fundamental energy quantum `h c / L`, the Dirac Casimir energy on
`|ν| ≤ 1/2` equals `(h c / L)(-1/12 + ν²)`. -/
lemma diracCasimirEnergy_eq_fundamentalEnergy_mul (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.diracCasimirEnergy c = F.fundamentalEnergy c * (-(1 / 12) + F.twist ^ 2) := by
  rw [diracCasimirEnergy_eq F c hν, fundamentalEnergy_eq_two_pi_hbar]

/-- In the Neveu-Schwarz (antiperiodic) sector, the massless Dirac fermion (central charge `1`)
has Casimir energy `-π ℏ c / (6 L)`. -/
lemma diracCasimirEnergy_neveuSchwarz (c : SpeedOfLight) (circumference : ℝ)
    (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).diracCasimirEnergy c =
      -(Real.pi * (ℏ : ℝ) * (c : ℝ) / (6 * circumference)) := by
  rw [diracCasimirEnergy, chiralCasimirEnergy_neveuSchwarz]
  ring

/-- In the Ramond (periodic) sector, the massless Dirac fermion has Casimir energy
`π ℏ c / (3 L)`. -/
lemma diracCasimirEnergy_ramond (c : SpeedOfLight) (circumference : ℝ)
    (hL : 0 < circumference) :
    (ramond circumference hL).diracCasimirEnergy c =
      Real.pi * (ℏ : ℝ) * (c : ℝ) / (3 * circumference) := by
  rw [diracCasimirEnergy, chiralCasimirEnergy_ramond]
  ring

/-!

## C. Twist-field Casimir energy shift and scaling dimension

Subtracting the untwisted Neveu-Schwarz vacuum energy isolates the energy cost of the boundary
twist. Dividing by the fundamental energy quantum `h c / L = 2π ℏ c / L` yields the
dimensionless U(1) twist-field scaling dimension `Δ_ν = ν²`, independent of the circle
circumference, the speed of light, and Planck's constant.

-/

/-- The Dirac Casimir energy shift relative to the untwisted Neveu-Schwarz vacuum on the same
circle. -/
def casimirEnergyShift (c : SpeedOfLight) : ℝ :=
  F.diracCasimirEnergy c -
    (neveuSchwarz F.circumference F.circumference_pos).diracCasimirEnergy c

/-- The Casimir energy shift is invariant under charge conjugation. -/
lemma casimirEnergyShift_chargeConjugate (c : SpeedOfLight) :
    F.chargeConjugate.casimirEnergyShift c = F.casimirEnergyShift c := by
  simp only [casimirEnergyShift, diracCasimirEnergy_chargeConjugate, chargeConjugate_circumference]

/-- The Casimir energy shift is periodic under integer spectral-flow shifts of the twist. -/
lemma casimirEnergyShift_shiftTwist (c : SpeedOfLight) (m : ℤ) :
    (F.shiftTwist m).casimirEnergyShift c = F.casimirEnergyShift c := by
  simp only [casimirEnergyShift, diracCasimirEnergy_shiftTwist, shiftTwist_circumference]

/-- Rescaling the circle circumference by a positive scale factor scales the Casimir energy shift
by the inverse of that factor. -/
lemma casimirEnergyShift_scaleCircumference (c : SpeedOfLight) (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).casimirEnergyShift c =
      scale⁻¹ * F.casimirEnergyShift c := by
  have hns : neveuSchwarz (F.scaleCircumference scale hscale).circumference
      (F.scaleCircumference scale hscale).circumference_pos =
      (neveuSchwarz F.circumference F.circumference_pos).scaleCircumference scale hscale := rfl
  rw [casimirEnergyShift, hns, diracCasimirEnergy_scaleCircumference,
    diracCasimirEnergy_scaleCircumference, casimirEnergyShift]
  ring

/-- On the vacuum branch `|ν| ≤ 1/2`, the Dirac Casimir energy shift relative to the
Neveu-Schwarz vacuum is `(2π ℏ c / L) ν²`. -/
lemma casimirEnergyShift_eq (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.casimirEnergyShift c =
      (2 * Real.pi * (ℏ : ℝ) * (c : ℝ) / F.circumference) * F.twist ^ 2 := by
  rw [casimirEnergyShift, diracCasimirEnergy_eq F c hν, diracCasimirEnergy_neveuSchwarz]
  ring

/-- Expressed in terms of the fundamental energy quantum `h c / L`, the Casimir energy shift on
`|ν| ≤ 1/2` equals `(h c / L) ν²`. -/
lemma casimirEnergyShift_eq_fundamentalEnergy_mul (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.casimirEnergyShift c = F.fundamentalEnergy c * F.twist ^ 2 := by
  rw [casimirEnergyShift_eq F c hν, fundamentalEnergy_eq_two_pi_hbar]

/-- The dimensionless U(1) twist-field scaling dimension extracted from the Casimir energy shift
via the state-operator correspondence: `Δ_ν = ΔE_Dirac(c) / (h c / L)`. -/
def twistScalingDimension (c : SpeedOfLight) : ℝ :=
  F.casimirEnergyShift c / F.fundamentalEnergy c

/-- On the vacuum branch `|ν| ≤ 1/2`, the dimensionless twist-field scaling dimension equals
`ν²`, independent of the circle circumference, the speed of light, and Planck's constant. -/
lemma twistScalingDimension_eq (c : SpeedOfLight) (hν : |F.twist| ≤ 1 / 2) :
    F.twistScalingDimension c = F.twist ^ 2 := by
  rw [twistScalingDimension, casimirEnergyShift_eq_fundamentalEnergy_mul F c hν]
  exact mul_div_cancel_left₀ (F.twist ^ 2) (F.fundamentalEnergy_ne_zero c)

/-- The Neveu-Schwarz vacuum has twist-field scaling dimension `0`. -/
lemma twistScalingDimension_neveuSchwarz (c : SpeedOfLight) (circumference : ℝ)
    (hL : 0 < circumference) :
    (neveuSchwarz circumference hL).twistScalingDimension c = 0 := by
  have h0 : |(neveuSchwarz circumference hL).twist| ≤ 1 / 2 := by
    simp only [neveuSchwarz_twist, abs_zero]
    norm_num
  rw [twistScalingDimension_eq _ c h0, neveuSchwarz_twist]
  norm_num

/-- The Ramond twist field (`ν = 1/2`) has scaling dimension `1/4` (sum of holomorphic and
antiholomorphic weights `1/8 + 1/8`). -/
lemma twistScalingDimension_ramond (c : SpeedOfLight) (circumference : ℝ)
    (hL : 0 < circumference) :
    (ramond circumference hL).twistScalingDimension c = 1 / 4 := by
  have hhalf : |(ramond circumference hL).twist| ≤ 1 / 2 := by
    simp only [ramond_twist]
    norm_num
  rw [twistScalingDimension_eq _ c hhalf, ramond_twist]
  norm_num

end

end ConformalFieldTheory.TwistedFermion
