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

Using `LinearPolarization` (`s` for transverse electric, `p` for transverse magnetic), we define
unified amplitude coefficients `reflectionCoeff` and `transmissionCoeff`, verify the four
tangential electromagnetic boundary-condition identities across the interface, and deduce energy
conservation `R + T = 1` and `[0, 1]` bounds for both polarizations.

## ii. Key results

- `Optics.Interface.PlanarDielectricInterface` : Refractive indices `n₁, n₂ > 0` across a
  planar interface.
- `Optics.Interface.SnellGeometry` : Refraction angles `(θ₁, θ₂)` satisfying Snell's law
  with `cos θ₁, cos θ₂ > 0`.
- `Optics.Interface.LinearPolarization` : Linear polarization mode (`s` or `p`).
- `Optics.Interface.SnellGeometry.reflectionCoeff`, `transmissionCoeff` : Unified Fresnel
  amplitude coefficients.
- `Optics.Interface.SnellGeometry.tangentialElectricContinuity_s`,
  `tangentialMagneticContinuity_s`, `tangentialMagneticContinuity_p`,
  `tangentialElectricContinuity_p` : Tangential field continuity identities.
- `Optics.Interface.SnellGeometry.reflectance_add_transmittance` : Energy conservation
  `R + T = 1` for both polarizations.

## iii. Table of contents

- A. Planar dielectric interface, Snell geometry, and polarization mode
  - A.1. Internal denominator positivity helpers
- B. Fresnel amplitude coefficients and Maxwell boundary-condition identities
- C. Reflectance, transmittance, and energy conservation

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

/-- Propagating-wave incidence and transmission angles `(θ₁, θ₂)` across a planar dielectric
interface `I`, satisfying Snell's law with `cos θ₁, cos θ₂ > 0`. -/
structure SnellGeometry (I : PlanarDielectricInterface) where
  /-- Incidence angle relative to the interface normal. -/
  θ₁ : ℝ
  /-- Transmission angle relative to the interface normal. -/
  θ₂ : ℝ
  hcos₁ : 0 < Real.cos θ₁
  hcos₂ : 0 < Real.cos θ₂
  snell : I.n₁ * Real.sin θ₁ = I.n₂ * Real.sin θ₂

/-- Linear polarization mode relative to the plane of incidence (`s` for transverse electric,
`p` for transverse magnetic). -/
inductive LinearPolarization where
  | s
  | p
deriving DecidableEq

namespace SnellGeometry

variable {I : PlanarDielectricInterface} (g : SnellGeometry I)

/-!

### A.1. Internal denominator positivity helpers

-/

private lemma denomS_pos : 0 < I.n₁ * Real.cos g.θ₁ + I.n₂ * Real.cos g.θ₂ := by
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

private lemma denomS_ne_zero : I.n₁ * Real.cos g.θ₁ + I.n₂ * Real.cos g.θ₂ ≠ 0 :=
  ne_of_gt g.denomS_pos

private lemma denomP_pos : 0 < I.n₂ * Real.cos g.θ₁ + I.n₁ * Real.cos g.θ₂ := by
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

private lemma denomP_ne_zero : I.n₂ * Real.cos g.θ₁ + I.n₁ * Real.cos g.θ₂ ≠ 0 :=
  ne_of_gt g.denomP_pos

/-!

## B. Fresnel amplitude coefficients and Maxwell boundary-condition identities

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
  have hden := g.denomS_ne_zero
  field_simp
  ring

lemma tangentialMagneticContinuity_s :
    I.n₁ * Real.cos g.θ₁ * (1 - g.reflectionCoeff .s) =
      I.n₂ * Real.cos g.θ₂ * g.transmissionCoeff .s := by
  rw [reflectionCoeff, transmissionCoeff]
  have hden := g.denomS_ne_zero
  field_simp
  ring

lemma tangentialMagneticContinuity_p :
    I.n₁ * (1 + g.reflectionCoeff .p) = I.n₂ * g.transmissionCoeff .p := by
  rw [reflectionCoeff, transmissionCoeff]
  have hden := g.denomP_ne_zero
  field_simp
  ring

lemma tangentialElectricContinuity_p :
    Real.cos g.θ₁ * (1 - g.reflectionCoeff .p) =
      Real.cos g.θ₂ * g.transmissionCoeff .p := by
  rw [reflectionCoeff, transmissionCoeff]
  have hden := g.denomP_ne_zero
  apply mul_right_cancel₀ hden
  rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hden, mul_assoc, div_mul_cancel₀ _ hden]
  ring

lemma transmissionCoeff_pos (pol : LinearPolarization) : 0 < g.transmissionCoeff pol := by
  have hn₁ := I.hn₁
  have hc₁ := g.hcos₁
  cases pol
  · rw [transmissionCoeff]
    have hden := g.denomS_pos
    positivity
  · rw [transmissionCoeff]
    have hden := g.denomP_pos
    positivity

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
  have hn₁ := I.hn₁
  have hn₂ := I.hn₂
  have hc₁ := g.hcos₁
  have hc₂ := g.hcos₂
  positivity

/-- Energy conservation `R + T = 1` for both linear polarizations. -/
lemma reflectance_add_transmittance (pol : LinearPolarization) :
    g.reflectance pol + g.transmittance pol = 1 := by
  have hinc : I.n₁ * Real.cos g.θ₁ ≠ 0 := ne_of_gt (mul_pos I.hn₁ g.hcos₁)
  cases pol
  · rw [reflectance, transmittance, reflectionCoeff, transmissionCoeff]
    have hden := g.denomS_ne_zero
    field_simp
    ring
  · rw [reflectance, transmittance, reflectionCoeff, transmissionCoeff]
    have hden := g.denomP_ne_zero
    field_simp
    ring

lemma reflectance_le_one (pol : LinearPolarization) : g.reflectance pol ≤ 1 := by
  linarith [g.reflectance_add_transmittance pol, g.transmittance_nonneg pol]

lemma transmittance_le_one (pol : LinearPolarization) : g.transmittance pol ≤ 1 := by
  linarith [g.reflectance_add_transmittance pol, g.reflectance_nonneg pol]

end SnellGeometry
end Interface
end Optics
