/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!

# Fresnel Equations at a Planar Dielectric Interface

Standard Born & Wolf single-interface Fresnel amplitude coefficients, reflectance, and
transmittance for propagating waves at a lossless nonmagnetic planar dielectric interface.

## i. Overview

We model a single planar interface between two homogeneous, isotropic, nonmagnetic lossless
dielectrics with positive real refractive indices `n₁, n₂ > 0`. A propagating refraction geometry
bundles incidence and transmission angles `θ₁, θ₂ ∈ [0, π / 2)` satisfying Snell's law
`n₁ * sin θ₁ = n₂ * sin θ₂`. Angles are represented in `ℝ` rather than `Real.Angle` because the
physical angles lie in the ordered interval `[0, π / 2)` and are used with order inequalities and
inverse trigonometric functions such as `Real.arctan`.

Using `LinearPolarization` (`s` for transverse electric, `p` for transverse magnetic), we define
unified amplitude coefficients `reflectionCoeff` and `transmissionCoeff`, verify the four
tangential electromagnetic boundary-condition identities across the interface, deduce energy
conservation `R + T = 1` and `[0, 1]` bounds for both polarizations, and prove the index-matched,
normal incidence, and Brewster's angle limits.

## ii. Key results

- `Optics.Interface.PlanarDielectricInterface` : Refractive indices `n₁, n₂ > 0` across a
  planar interface.
- `Optics.Interface.SnellGeometry` : Refraction angles `(θ₁, θ₂)` in `[0, π / 2)` satisfying
  Snell's law.
- `Optics.Interface.LinearPolarization` : Linear polarization mode (`s` or `p`).
- `Optics.Interface.SnellGeometry.reflectionCoeff`, `transmissionCoeff` : Unified Fresnel
  amplitude coefficients.
- `Optics.Interface.SnellGeometry.tangentialElectricContinuity_s`,
  `tangentialMagneticContinuity_s`, `tangentialMagneticContinuity_p`,
  `tangentialElectricContinuity_p` : Tangential field continuity identities.
- `Optics.Interface.SnellGeometry.reflectance_add_transmittance` : Energy conservation
  `R + T = 1` for both polarizations.
- `Optics.Interface.SnellGeometry.θ₁_eq_θ₂_of_matched` : Equal angles across an index-matched
  interface.
- `Optics.Interface.PlanarDielectricInterface.normalIncidence` : Normal-incidence `SnellGeometry`.
- `Optics.Interface.SnellGeometry.reflectance_normalIncidence`,
  `transmittance_normalIncidence` : Explicit normal-incidence power fractions.
- `Optics.Interface.PlanarDielectricInterface.brewsterAngle`, `brewsterIncidence` : Brewster's
  angle `arctan (n₂ / n₁)` and its `SnellGeometry`.
- `Optics.Interface.SnellGeometry.reflectance_brewsterIncidence_p` : Zero p-polarized reflectance
  at Brewster's angle.

## iii. Table of contents

- A. Planar dielectric interface, Snell geometry, and polarization mode
  - A.1. Internal denominator helpers
- B. Fresnel amplitude coefficients and boundary-condition identities
- C. Reflectance, transmittance, and energy conservation
- D. Limiting cases
  - D.1. Matched indices
  - D.2. Normal incidence
  - D.3. Brewster's angle

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §1.5. [ref: born_wolf_optics]

-/

@[expose] public section

namespace Optics
namespace Interface

/-!

## A. Planar dielectric interface, Snell geometry, and polarization mode

-/

/-- A planar interface separating two homogeneous, isotropic, nonmagnetic lossless media with
positive real refractive indices `n₁` (incident side) and `n₂` (transmitted side). -/
structure PlanarDielectricInterface where
  /-- Incident-medium refractive index. -/
  n₁ : ℝ
  /-- Transmitted-medium refractive index. -/
  n₂ : ℝ
  hn₁ : 0 < n₁
  hn₂ : 0 < n₂

/-- Propagating-wave incidence and transmission angles `(θ₁, θ₂)` in `[0, π / 2)` across a planar
dielectric interface `I`, satisfying Snell's law. -/
structure SnellGeometry (I : PlanarDielectricInterface) where
  /-- Incidence angle relative to the interface normal. -/
  θ₁ : ℝ
  /-- Transmission angle relative to the interface normal. -/
  θ₂ : ℝ
  hθ₁ : θ₁ ∈ Set.Ico 0 (Real.pi / 2)
  hθ₂ : θ₂ ∈ Set.Ico 0 (Real.pi / 2)
  snell : I.n₁ * Real.sin θ₁ = I.n₂ * Real.sin θ₂

/-- Linear polarization mode relative to the plane of incidence (`s` for transverse electric,
`p` for transverse magnetic). -/
inductive LinearPolarization where
  | s
  | p
deriving DecidableEq

namespace SnellGeometry

variable {I : PlanarDielectricInterface} (g : SnellGeometry I)

lemma cos_θ₁_pos : 0 < Real.cos g.θ₁ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hθ₁.1], g.hθ₁.2⟩

lemma cos_θ₂_pos : 0 < Real.cos g.θ₂ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hθ₂.1], g.hθ₂.2⟩

/-!

### A.1. Internal denominator helpers

-/

private lemma denomS_ne_zero : I.n₁ * Real.cos g.θ₁ + I.n₂ * Real.cos g.θ₂ ≠ 0 := by
  positivity [I.hn₁, I.hn₂, g.cos_θ₁_pos, g.cos_θ₂_pos]

private lemma denomP_ne_zero : I.n₂ * Real.cos g.θ₁ + I.n₁ * Real.cos g.θ₂ ≠ 0 := by
  positivity [I.hn₁, I.hn₂, g.cos_θ₁_pos, g.cos_θ₂_pos]

/-!

## B. Fresnel amplitude coefficients and boundary-condition identities

-/

/-- Fresnel amplitude reflection coefficient for polarization `pol` (Born & Wolf §1.5). -/
noncomputable def reflectionCoeff (pol : LinearPolarization) : ℝ :=
  match pol with
  | .s => (I.n₁ * Real.cos g.θ₁ - I.n₂ * Real.cos g.θ₂) /
      (I.n₁ * Real.cos g.θ₁ + I.n₂ * Real.cos g.θ₂)
  | .p => (I.n₂ * Real.cos g.θ₁ - I.n₁ * Real.cos g.θ₂) /
      (I.n₂ * Real.cos g.θ₁ + I.n₁ * Real.cos g.θ₂)

/-- Fresnel amplitude transmission coefficient for polarization `pol` (Born & Wolf §1.5). -/
noncomputable def transmissionCoeff (pol : LinearPolarization) : ℝ :=
  match pol with
  | .s => (2 * I.n₁ * Real.cos g.θ₁) /
      (I.n₁ * Real.cos g.θ₁ + I.n₂ * Real.cos g.θ₂)
  | .p => (2 * I.n₁ * Real.cos g.θ₁) /
      (I.n₂ * Real.cos g.θ₁ + I.n₁ * Real.cos g.θ₂)

lemma tangentialElectricContinuity_s :
    1 + g.reflectionCoeff .s = g.transmissionCoeff .s := by
  rw [reflectionCoeff, transmissionCoeff]
  field_simp [g.denomS_ne_zero]
  ring

lemma tangentialMagneticContinuity_s :
    I.n₁ * Real.cos g.θ₁ * (1 - g.reflectionCoeff .s) =
      I.n₂ * Real.cos g.θ₂ * g.transmissionCoeff .s := by
  rw [reflectionCoeff, transmissionCoeff]
  field_simp [g.denomS_ne_zero]
  ring

lemma tangentialMagneticContinuity_p :
    I.n₁ * (1 + g.reflectionCoeff .p) = I.n₂ * g.transmissionCoeff .p := by
  rw [reflectionCoeff, transmissionCoeff]
  field_simp [g.denomP_ne_zero]
  ring

lemma tangentialElectricContinuity_p :
    Real.cos g.θ₁ * (1 - g.reflectionCoeff .p) =
      Real.cos g.θ₂ * g.transmissionCoeff .p := by
  rw [reflectionCoeff, transmissionCoeff]
  apply mul_right_cancel₀ g.denomP_ne_zero
  rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ g.denomP_ne_zero, mul_assoc,
    div_mul_cancel₀ _ g.denomP_ne_zero]
  ring

lemma transmissionCoeff_pos (pol : LinearPolarization) : 0 < g.transmissionCoeff pol := by
  cases pol <;> rw [transmissionCoeff] <;>
    positivity [I.hn₁, I.hn₂, g.cos_θ₁_pos, g.cos_θ₂_pos]

/-!

## C. Reflectance, transmittance, and energy conservation

-/

/-- Intensity reflectance `R = r ^ 2` for polarization `pol`. -/
noncomputable def reflectance (pol : LinearPolarization) : ℝ :=
  g.reflectionCoeff pol ^ 2

/-- Intensity transmittance `T = (n₂ cos θ₂ / (n₁ cos θ₁)) * t ^ 2` for polarization `pol`. -/
noncomputable def transmittance (pol : LinearPolarization) : ℝ :=
  ((I.n₂ * Real.cos g.θ₂) / (I.n₁ * Real.cos g.θ₁)) * g.transmissionCoeff pol ^ 2

lemma reflectance_nonneg (pol : LinearPolarization) : 0 ≤ g.reflectance pol := by
  rw [reflectance]
  positivity

lemma transmittance_nonneg (pol : LinearPolarization) : 0 ≤ g.transmittance pol := by
  rw [transmittance]
  positivity [I.hn₁, I.hn₂, g.cos_θ₁_pos, g.cos_θ₂_pos]

/-- Energy conservation `R + T = 1` for both linear polarizations. -/
lemma reflectance_add_transmittance (pol : LinearPolarization) :
    g.reflectance pol + g.transmittance pol = 1 := by
  have hinc : I.n₁ * Real.cos g.θ₁ ≠ 0 := by positivity [I.hn₁, g.cos_θ₁_pos]
  cases pol <;>
  · rw [reflectance, transmittance, reflectionCoeff, transmissionCoeff]
    field_simp [g.denomS_ne_zero, g.denomP_ne_zero]
    ring

lemma reflectance_le_one (pol : LinearPolarization) : g.reflectance pol ≤ 1 := by
  linarith [g.reflectance_add_transmittance pol, g.transmittance_nonneg pol]

lemma transmittance_le_one (pol : LinearPolarization) : g.transmittance pol ≤ 1 := by
  linarith [g.reflectance_add_transmittance pol, g.reflectance_nonneg pol]

/-!

## D. Limiting cases

### D.1. Matched indices

-/

/-- Equal refractive indices give equal incidence and transmission angles in `[0, π / 2)`. -/
lemma θ₁_eq_θ₂_of_matched (hn : I.n₁ = I.n₂) : g.θ₁ = g.θ₂ := by
  have hsin : Real.sin g.θ₁ = Real.sin g.θ₂ :=
    mul_left_cancel₀ I.hn₂.ne' (hn ▸ g.snell)
  exact Real.strictMonoOn_sin.injOn
    ⟨by linarith [Real.pi_pos, g.hθ₁.1], g.hθ₁.2.le⟩
    ⟨by linarith [Real.pi_pos, g.hθ₂.1], g.hθ₂.2.le⟩
    hsin

/-- An index-matched interface reflects neither polarization. -/
lemma reflectionCoeff_eq_zero_of_matched (pol : LinearPolarization)
    (hn : I.n₁ = I.n₂) : g.reflectionCoeff pol = 0 := by
  cases pol <;> simp [reflectionCoeff, hn, g.θ₁_eq_θ₂_of_matched hn]

/-- Both polarizations cross an index-matched interface unchanged. -/
lemma transmissionCoeff_eq_one_of_matched (pol : LinearPolarization)
    (hn : I.n₁ = I.n₂) : g.transmissionCoeff pol = 1 := by
  cases pol
  · rw [← g.tangentialElectricContinuity_s, g.reflectionCoeff_eq_zero_of_matched .s hn, add_zero]
  · apply mul_left_cancel₀ I.hn₂.ne'
    rw [← g.tangentialMagneticContinuity_p, g.reflectionCoeff_eq_zero_of_matched .p hn, hn,
      add_zero]

lemma reflectance_eq_zero_of_matched (pol : LinearPolarization)
    (hn : I.n₁ = I.n₂) : g.reflectance pol = 0 := by
  simp [reflectance, g.reflectionCoeff_eq_zero_of_matched pol hn]

lemma transmittance_eq_one_of_matched (pol : LinearPolarization)
    (hn : I.n₁ = I.n₂) : g.transmittance pol = 1 := by
  linarith [g.reflectance_add_transmittance pol, g.reflectance_eq_zero_of_matched pol hn]

end SnellGeometry

/-!

### D.2. Normal incidence

-/

namespace PlanarDielectricInterface

/-- Normal-incidence `SnellGeometry` (`θ₁ = 0`, `θ₂ = 0`) for a planar dielectric interface. -/
@[simps]
def normalIncidence (I : PlanarDielectricInterface) : SnellGeometry I where
  θ₁ := 0
  θ₂ := 0
  hθ₁ := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  hθ₂ := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  snell := by simp

end PlanarDielectricInterface

namespace SnellGeometry

@[simp]
lemma reflectionCoeff_normalIncidence_s (I : PlanarDielectricInterface) :
    I.normalIncidence.reflectionCoeff .s = (I.n₁ - I.n₂) / (I.n₁ + I.n₂) := by
  simp [reflectionCoeff]

@[simp]
lemma reflectionCoeff_normalIncidence_p (I : PlanarDielectricInterface) :
    I.normalIncidence.reflectionCoeff .p = (I.n₂ - I.n₁) / (I.n₂ + I.n₁) := by
  simp [reflectionCoeff]

/-- At normal incidence, the s and p polarizations have the same transmission amplitude. -/
@[simp]
lemma transmissionCoeff_normalIncidence (I : PlanarDielectricInterface)
    (pol : LinearPolarization) :
    I.normalIncidence.transmissionCoeff pol = (2 * I.n₁) / (I.n₁ + I.n₂) := by
  cases pol <;> simp [transmissionCoeff, add_comm I.n₂ I.n₁]

/-- At normal incidence, the Born & Wolf convention for the reflected p-polarization
basis gives opposite signs for the two reflection amplitudes, `r_p = -r_s`. -/
lemma reflectionCoeff_normalIncidence_p_eq_neg_s (I : PlanarDielectricInterface) :
    I.normalIncidence.reflectionCoeff .p = -I.normalIncidence.reflectionCoeff .s := by
  simp [← neg_div, add_comm]

/-- Normal-incidence reflectance is independent of polarization. -/
@[simp]
lemma reflectance_normalIncidence (I : PlanarDielectricInterface) (pol : LinearPolarization) :
    I.normalIncidence.reflectance pol = ((I.n₁ - I.n₂) / (I.n₁ + I.n₂)) ^ 2 := by
  cases pol
  · simp [reflectance]
  · rw [reflectance, reflectionCoeff_normalIncidence_p_eq_neg_s, neg_sq,
      reflectionCoeff_normalIncidence_s]

/-- Normal-incidence transmittance includes the ratio of refractive indices in the
transmitted and incident power fluxes. -/
@[simp]
lemma transmittance_normalIncidence (I : PlanarDielectricInterface) (pol : LinearPolarization) :
    I.normalIncidence.transmittance pol = 4 * I.n₁ * I.n₂ / (I.n₁ + I.n₂) ^ 2 := by
  simp only [transmittance, PlanarDielectricInterface.normalIncidence_θ₁,
    PlanarDielectricInterface.normalIncidence_θ₂, Real.cos_zero, mul_one,
    transmissionCoeff_normalIncidence]
  field_simp [I.hn₁.ne']
  ring

lemma reflectance_normalIncidence_p_eq_s (I : PlanarDielectricInterface) :
    I.normalIncidence.reflectance .p = I.normalIncidence.reflectance .s := by
  simp

end SnellGeometry

/-!

### D.3. Brewster's angle

-/

namespace PlanarDielectricInterface

/-- Brewster's angle `arctan (n₂ / n₁)` for a planar dielectric interface. -/
noncomputable def brewsterAngle (I : PlanarDielectricInterface) : ℝ :=
  Real.arctan (I.n₂ / I.n₁)

lemma brewsterAngle_mem_Ioo (I : PlanarDielectricInterface) :
    I.brewsterAngle ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [brewsterAngle]
  exact ⟨Real.arctan_pos.mpr (div_pos I.hn₂ I.hn₁), Real.arctan_lt_pi_div_two _⟩

/-- Brewster-incidence `SnellGeometry` with incidence angle `arctan (n₂ / n₁)` and
complementary transmission angle `π / 2 - arctan (n₂ / n₁)`. -/
@[simps]
noncomputable def brewsterIncidence (I : PlanarDielectricInterface) : SnellGeometry I where
  θ₁ := I.brewsterAngle
  θ₂ := Real.pi / 2 - I.brewsterAngle
  hθ₁ := ⟨I.brewsterAngle_mem_Ioo.1.le, I.brewsterAngle_mem_Ioo.2⟩
  hθ₂ := ⟨by linarith [I.brewsterAngle_mem_Ioo.2], by linarith [I.brewsterAngle_mem_Ioo.1]⟩
  snell := by
    rw [Real.sin_pi_div_two_sub]
    have hcos : Real.cos I.brewsterAngle ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, I.brewsterAngle_mem_Ioo.1],
          I.brewsterAngle_mem_Ioo.2⟩).ne'
    have htan : Real.sin I.brewsterAngle / Real.cos I.brewsterAngle = I.n₂ / I.n₁ := by
      rw [← Real.tan_eq_sin_div_cos, brewsterAngle, Real.tan_arctan]
    field_simp [hcos, I.hn₁.ne'] at htan
    linarith

end PlanarDielectricInterface

namespace SnellGeometry

variable {I : PlanarDielectricInterface} (g : SnellGeometry I)

/-- At Brewster's condition `θ₁ + θ₂ = π / 2`, p-polarized amplitude reflection vanishes. -/
lemma reflectionCoeff_p_eq_zero_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) :
    g.reflectionCoeff .p = 0 := by
  have hs := g.snell
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_pi_div_two_sub g.θ₂,
    show Real.pi / 2 - g.θ₁ = g.θ₂ by linarith,
    show Real.pi / 2 - g.θ₂ = g.θ₁ by linarith] at hs
  simp [reflectionCoeff, hs]

lemma reflectance_p_eq_zero_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) :
    g.reflectance .p = 0 := by
  simp [reflectance, g.reflectionCoeff_p_eq_zero_of_brewster hbrew]

lemma transmittance_p_eq_one_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) :
    g.transmittance .p = 1 := by
  linarith [g.reflectance_add_transmittance .p, g.reflectance_p_eq_zero_of_brewster hbrew]

/-- At Brewster's incidence, the incidence and transmission angles sum to `π / 2`. -/
lemma brewsterIncidence_θ₁_add_θ₂ (I : PlanarDielectricInterface) :
    I.brewsterIncidence.θ₁ + I.brewsterIncidence.θ₂ = Real.pi / 2 := by
  simp

/-- At Brewster's angle, p-polarized amplitude reflection vanishes. -/
lemma reflectionCoeff_brewsterIncidence_p (I : PlanarDielectricInterface) :
    I.brewsterIncidence.reflectionCoeff .p = 0 :=
  I.brewsterIncidence.reflectionCoeff_p_eq_zero_of_brewster (brewsterIncidence_θ₁_add_θ₂ I)

/-- At Brewster's angle, p-polarized reflectance vanishes. -/
lemma reflectance_brewsterIncidence_p (I : PlanarDielectricInterface) :
    I.brewsterIncidence.reflectance .p = 0 :=
  I.brewsterIncidence.reflectance_p_eq_zero_of_brewster (brewsterIncidence_θ₁_add_θ₂ I)

/-- At Brewster's angle, p-polarized transmittance equals `1`. -/
lemma transmittance_brewsterIncidence_p (I : PlanarDielectricInterface) :
    I.brewsterIncidence.transmittance .p = 1 :=
  I.brewsterIncidence.transmittance_p_eq_one_of_brewster (brewsterIncidence_θ₁_add_θ₂ I)

end SnellGeometry
end Interface
end Optics
