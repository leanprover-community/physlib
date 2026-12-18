/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

# Fresnel Equations at a Planar Dielectric Interface

Standard Born & Wolf single-interface Fresnel amplitude coefficients, reflectance, and
transmittance for propagating waves at a lossless nonmagnetic planar dielectric interface.

## i. Overview

We model a single planar interface between two homogeneous, isotropic, nonmagnetic lossless
dielectrics with positive real refractive indices `n₁, n₂ > 0`. A propagating refraction geometry
bundles incidence and transmission angles `θ₁, θ₂` satisfying Snell's law
`n₁ * sin θ₁ = n₂ * sin θ₂` with positive propagation-axis cosines `cos θ₁, cos θ₂ > 0`.

Rather than introducing detached 2-port scattering arrays, we define the standard s-polarized
(transverse electric) and p-polarized (transverse magnetic) amplitude reflection and transmission
coefficients `(rS, tS)` and `(rP, tP)` in the Born & Wolf convention, verify their tangential
electromagnetic boundary-condition identities (`1 + rS = tS`,
`n₁ cos θ₁ (1 - rS) = n₂ cos θ₂ tS`, `n₁ (1 + rP) = n₂ tP`, and
`cos θ₁ (1 - rP) = cos θ₂ tP`), and deduce energy conservation `R + T = 1`, `[0, 1]` bounds,
normal incidence limits, index-matched transparency, and Brewster's condition `rP = 0` at
`θ₁ + θ₂ = π / 2`.

This interface abstraction is designed so that future electromagnetic wave modules can derive
`SnellGeometry` and the tangential continuity hypotheses directly from Maxwell's equations on
plane-wave solutions.

## ii. Key results

- `Optics.Interface.PlanarDielectricInterface` : Refractive indices `n₁, n₂ > 0` across a
  planar interface.
- `Optics.Interface.SnellGeometry` : Refraction angles `(θ₁, θ₂)` satisfying Snell's law
  with `cos θ₁, cos θ₂ > 0`.
- `Optics.Interface.SnellGeometry.one_add_rS_eq_tS`, `tangential_H_s`, `tangential_H_p`,
  `tangential_E_p` : Tangential field continuity identities across the interface.
- `Optics.Interface.SnellGeometry.reflectanceS_add_transmittanceS`,
  `reflectanceP_add_transmittanceP` : Energy conservation `R + T = 1` for both polarizations.
- `Optics.Interface.SnellGeometry.rP_eq_zero_of_brewster` : Zero p-polarized reflection at
  Brewster's condition `θ₁ + θ₂ = π / 2`.

## iii. Table of contents

- A. Planar dielectric interface and Snell refraction geometry
- B. Fresnel amplitude coefficients and Maxwell boundary-condition identities
- C. Reflectance, transmittance, and energy conservation
- D. Normal incidence, matched indices, and Brewster's angle

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §1.5. [ref: born_wolf_optics]

-/

@[expose] public section

namespace Optics
namespace Interface

/-!

## A. Planar dielectric interface and Snell refraction geometry

-/

/-- A planar interface separating two homogeneous, isotropic, nonmagnetic lossless media with
positive real refractive indices `n₁` (incident side) and `n₂` (transmitted side). -/
structure PlanarDielectricInterface where
  /-- Refractive index of the incident medium. -/
  n₁ : ℝ
  /-- Refractive index of the transmitted medium. -/
  n₂ : ℝ
  /-- Positivity of the incident refractive index. -/
  hn₁ : 0 < n₁
  /-- Positivity of the transmitted refractive index. -/
  hn₂ : 0 < n₂

/-- Propagating-wave incidence and transmission angles `(θ₁, θ₂)` across a planar dielectric
interface `I`, satisfying Snell's law and excluding grazing or evanescent regimes
(`cos θ₁ > 0`, `cos θ₂ > 0`). -/
structure SnellGeometry (I : PlanarDielectricInterface) where
  /-- Angle of incidence relative to the interface normal. -/
  θ₁ : ℝ
  /-- Angle of transmission (refraction) relative to the interface normal. -/
  θ₂ : ℝ
  /-- Forward propagation cosine in the incident medium. -/
  hcos₁ : 0 < Real.cos θ₁
  /-- Forward propagation cosine in the transmitted medium. -/
  hcos₂ : 0 < Real.cos θ₂
  /-- Snell's law of refraction `n₁ sin θ₁ = n₂ sin θ₂`. -/
  snell : I.n₁ * Real.sin θ₁ = I.n₂ * Real.sin θ₂

namespace PlanarDielectricInterface

/-- Normal-incidence `SnellGeometry` (`θ₁ = 0`, `θ₂ = 0`) for any interface `I`. -/
def normalIncidence (I : PlanarDielectricInterface) : SnellGeometry I where
  θ₁ := 0
  θ₂ := 0
  hcos₁ := by simp
  hcos₂ := by simp
  snell := by simp

end PlanarDielectricInterface

namespace SnellGeometry

variable {I : PlanarDielectricInterface} (g : SnellGeometry I)

/-- Denominator `n₁ cos θ₁ + n₂ cos θ₂` of the s-polarized Fresnel coefficients. -/
noncomputable def denomS : ℝ :=
  I.n₁ * Real.cos g.θ₁ + I.n₂ * Real.cos g.θ₂

/-- Denominator `n₂ cos θ₁ + n₁ cos θ₂` of the p-polarized Fresnel coefficients. -/
noncomputable def denomP : ℝ :=
  I.n₂ * Real.cos g.θ₁ + I.n₁ * Real.cos g.θ₂

lemma denomS_pos : 0 < g.denomS := by
  unfold denomS
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

lemma denomS_ne_zero : g.denomS ≠ 0 :=
  ne_of_gt g.denomS_pos

lemma denomP_pos : 0 < g.denomP := by
  unfold denomP
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

lemma denomP_ne_zero : g.denomP ≠ 0 :=
  ne_of_gt g.denomP_pos

/-!

## B. Fresnel amplitude coefficients and Maxwell boundary-condition identities

-/

/-- Amplitude reflection coefficient `r_s` for s-polarized light. -/
noncomputable def rS : ℝ :=
  (I.n₁ * Real.cos g.θ₁ - I.n₂ * Real.cos g.θ₂) / g.denomS

/-- Amplitude transmission coefficient `t_s` for s-polarized light. -/
noncomputable def tS : ℝ :=
  (2 * I.n₁ * Real.cos g.θ₁) / g.denomS

/-- Amplitude reflection coefficient `r_p` for p-polarized light (Born & Wolf §1.5). -/
noncomputable def rP : ℝ :=
  (I.n₂ * Real.cos g.θ₁ - I.n₁ * Real.cos g.θ₂) / g.denomP

/-- Amplitude transmission coefficient `t_p` for p-polarized light (Born & Wolf §1.5). -/
noncomputable def tP : ℝ :=
  (2 * I.n₁ * Real.cos g.θ₁) / g.denomP

/-- Tangential electric field continuity for s-polarization: `1 + r_s = t_s`. -/
lemma one_add_rS_eq_tS : 1 + g.rS = g.tS := by
  unfold rS tS denomS
  have hden := g.denomS_ne_zero
  unfold denomS at hden
  field_simp
  ring

/-- Tangential magnetic field continuity for s-polarization:
`n₁ cos θ₁ (1 - r_s) = n₂ cos θ₂ t_s`. -/
lemma tangential_H_s :
    I.n₁ * Real.cos g.θ₁ * (1 - g.rS) = I.n₂ * Real.cos g.θ₂ * g.tS := by
  unfold rS tS denomS
  have hden := g.denomS_ne_zero
  unfold denomS at hden
  field_simp
  ring

/-- Tangential magnetic field continuity for p-polarization: `n₁ (1 + r_p) = n₂ t_p`. -/
lemma tangential_H_p : I.n₁ * (1 + g.rP) = I.n₂ * g.tP := by
  unfold rP tP denomP
  have hden := g.denomP_ne_zero
  unfold denomP at hden
  field_simp
  ring

/-- Tangential electric field continuity for p-polarization:
`cos θ₁ (1 - r_p) = cos θ₂ t_p`. -/
lemma tangential_E_p : Real.cos g.θ₁ * (1 - g.rP) = Real.cos g.θ₂ * g.tP := by
  unfold rP tP denomP
  have hden := g.denomP_ne_zero
  unfold denomP at hden
  apply mul_right_cancel₀ hden
  rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hden, mul_assoc, div_mul_cancel₀ _ hden]
  ring

lemma tS_pos : 0 < g.tS := by
  unfold tS
  have hn₁ := I.hn₁
  have hc₁ := g.hcos₁
  have hden := g.denomS_pos
  positivity

lemma tP_pos : 0 < g.tP := by
  unfold tP
  have hn₁ := I.hn₁
  have hc₁ := g.hcos₁
  have hden := g.denomP_pos
  positivity

/-!

## C. Reflectance, transmittance, and energy conservation

-/

/-- Intensity reflectance `R_s = r_s ^ 2` for s-polarized light. -/
noncomputable def reflectanceS : ℝ :=
  g.rS ^ 2

/-- Intensity transmittance `T_s = (n₂ cos θ₂ / (n₁ cos θ₁)) * t_s ^ 2` for s-polarized light. -/
noncomputable def transmittanceS : ℝ :=
  ((I.n₂ * Real.cos g.θ₂) / (I.n₁ * Real.cos g.θ₁)) * g.tS ^ 2

/-- Intensity reflectance `R_p = r_p ^ 2` for p-polarized light. -/
noncomputable def reflectanceP : ℝ :=
  g.rP ^ 2

/-- Intensity transmittance `T_p = (n₂ cos θ₂ / (n₁ cos θ₁)) * t_p ^ 2` for p-polarized light. -/
noncomputable def transmittanceP : ℝ :=
  ((I.n₂ * Real.cos g.θ₂) / (I.n₁ * Real.cos g.θ₁)) * g.tP ^ 2

lemma reflectanceS_nonneg : 0 ≤ g.reflectanceS := by
  unfold reflectanceS
  positivity

lemma transmittanceS_nonneg : 0 ≤ g.transmittanceS := by
  unfold transmittanceS
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

lemma reflectanceP_nonneg : 0 ≤ g.reflectanceP := by
  unfold reflectanceP
  positivity

lemma transmittanceP_nonneg : 0 ≤ g.transmittanceP := by
  unfold transmittanceP
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

/-- Energy conservation for s-polarized light: `R_s + T_s = 1`. -/
lemma reflectanceS_add_transmittanceS : g.reflectanceS + g.transmittanceS = 1 := by
  unfold reflectanceS transmittanceS rS tS denomS
  have hden := g.denomS_ne_zero
  unfold denomS at hden
  have hinc : I.n₁ * Real.cos g.θ₁ ≠ 0 := ne_of_gt (mul_pos I.hn₁ g.hcos₁)
  field_simp
  ring

/-- Energy conservation for p-polarized light: `R_p + T_p = 1`. -/
lemma reflectanceP_add_transmittanceP : g.reflectanceP + g.transmittanceP = 1 := by
  unfold reflectanceP transmittanceP rP tP denomP
  have hden := g.denomP_ne_zero
  unfold denomP at hden
  have hinc : I.n₁ * Real.cos g.θ₁ ≠ 0 := ne_of_gt (mul_pos I.hn₁ g.hcos₁)
  field_simp
  ring

lemma reflectanceS_le_one : g.reflectanceS ≤ 1 := by
  linarith [g.reflectanceS_add_transmittanceS, g.transmittanceS_nonneg]

lemma transmittanceS_le_one : g.transmittanceS ≤ 1 := by
  linarith [g.reflectanceS_add_transmittanceS, g.reflectanceS_nonneg]

lemma reflectanceP_le_one : g.reflectanceP ≤ 1 := by
  linarith [g.reflectanceP_add_transmittanceP, g.transmittanceP_nonneg]

lemma transmittanceP_le_one : g.transmittanceP ≤ 1 := by
  linarith [g.reflectanceP_add_transmittanceP, g.reflectanceP_nonneg]

/-!

## D. Normal incidence, matched indices, and Brewster's angle

-/

@[simp]
lemma rS_normal (I : PlanarDielectricInterface) :
    (PlanarDielectricInterface.normalIncidence I).rS = (I.n₁ - I.n₂) / (I.n₁ + I.n₂) := by
  simp [PlanarDielectricInterface.normalIncidence, rS, denomS]

@[simp]
lemma tS_normal (I : PlanarDielectricInterface) :
    (PlanarDielectricInterface.normalIncidence I).tS = (2 * I.n₁) / (I.n₁ + I.n₂) := by
  simp [PlanarDielectricInterface.normalIncidence, tS, denomS]

@[simp]
lemma rP_normal (I : PlanarDielectricInterface) :
    (PlanarDielectricInterface.normalIncidence I).rP = (I.n₂ - I.n₁) / (I.n₂ + I.n₁) := by
  simp [PlanarDielectricInterface.normalIncidence, rP, denomP]

@[simp]
lemma tP_normal (I : PlanarDielectricInterface) :
    (PlanarDielectricInterface.normalIncidence I).tP = (2 * I.n₁) / (I.n₂ + I.n₁) := by
  simp [PlanarDielectricInterface.normalIncidence, tP, denomP]

lemma rP_normal_eq_neg_rS_normal (I : PlanarDielectricInterface) :
    (PlanarDielectricInterface.normalIncidence I).rP =
      -(PlanarDielectricInterface.normalIncidence I).rS := by
  simp only [rP_normal, rS_normal]
  have h : I.n₁ + I.n₂ ≠ 0 := ne_of_gt (add_pos I.hn₁ I.hn₂)
  have h' : I.n₂ + I.n₁ ≠ 0 := ne_of_gt (add_pos I.hn₂ I.hn₁)
  field_simp
  ring

lemma reflectanceP_normal_eq_reflectanceS_normal (I : PlanarDielectricInterface) :
    (PlanarDielectricInterface.normalIncidence I).reflectanceP =
      (PlanarDielectricInterface.normalIncidence I).reflectanceS := by
  rw [reflectanceP, reflectanceS, rP_normal_eq_neg_rS_normal, neg_sq]

/-- Index-matched transparency: when `n₁ = n₂` and `θ₁ = θ₂`, reflection vanishes and
transmission is unity for both polarizations. -/
lemma rS_eq_zero_of_matched (hn : I.n₁ = I.n₂) (hθ : g.θ₁ = g.θ₂) : g.rS = 0 := by
  simp [rS, hn, hθ]

lemma rP_eq_zero_of_matched (hn : I.n₁ = I.n₂) (hθ : g.θ₁ = g.θ₂) : g.rP = 0 := by
  simp [rP, hn, hθ]

lemma tS_eq_one_of_matched (hn : I.n₁ = I.n₂) (hθ : g.θ₁ = g.θ₂) : g.tS = 1 := by
  unfold tS denomS
  have hden := g.denomS_ne_zero
  unfold denomS at hden
  rw [hn, hθ] at hden ⊢
  rw [div_eq_one_iff_eq hden]
  ring

lemma tP_eq_one_of_matched (hn : I.n₁ = I.n₂) (hθ : g.θ₁ = g.θ₂) : g.tP = 1 := by
  unfold tP denomP
  have hden := g.denomP_ne_zero
  unfold denomP at hden
  rw [hn, hθ] at hden ⊢
  rw [div_eq_one_iff_eq hden]
  ring

/-- Brewster's condition: when reflected and transmitted rays are orthogonal (`θ₁ + θ₂ = π / 2`),
p-polarized amplitude reflection `r_p` vanishes and transmittance equals `1`. -/
lemma rP_eq_zero_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) : g.rP = 0 := by
  have hθ₂ : g.θ₂ = Real.pi / 2 - g.θ₁ := by linarith
  have hθ₁ : g.θ₁ = Real.pi / 2 - g.θ₂ := by linarith
  have hcos₂ : Real.cos g.θ₂ = Real.sin g.θ₁ := by
    rw [hθ₂, Real.cos_sub]
    simp
  have hcos₁ : Real.cos g.θ₁ = Real.sin g.θ₂ := by
    rw [hθ₁, Real.cos_sub]
    simp
  have hnum : I.n₂ * Real.cos g.θ₁ - I.n₁ * Real.cos g.θ₂ = 0 := by
    rw [hcos₁, hcos₂]
    linarith [g.snell]
  simp [rP, hnum]

/-- At Brewster's condition `θ₁ + θ₂ = π / 2`, p-polarized reflectance vanishes. -/
lemma reflectanceP_eq_zero_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) :
    g.reflectanceP = 0 := by
  simp [reflectanceP, g.rP_eq_zero_of_brewster hbrew]

/-- At Brewster's condition `θ₁ + θ₂ = π / 2`, p-polarized transmittance equals `1`. -/
lemma transmittanceP_eq_one_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) :
    g.transmittanceP = 1 := by
  linarith [g.reflectanceP_add_transmittanceP, g.reflectanceP_eq_zero_of_brewster hbrew]

end SnellGeometry
end Interface
end Optics
