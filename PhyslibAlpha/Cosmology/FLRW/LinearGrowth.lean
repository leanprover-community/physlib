/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.Cosmology.FLRW.Solutions
/-!

# Linear growth of matter perturbations

## i. Overview

Let `ρ` be the mean density of pressureless matter in an FLRW universe and `δ = δρ / ρ` the
density contrast, the fractional overdensity relative to that mean. On scales much smaller than
the Hubble radius `c / H`, where Newtonian gravity applies, a small `δ` obeys the linear growth
equation `δ̈ + 2 H δ̇ = 4 π G ρ δ`. The term `2 H δ̇` is the Hubble drag: the expansion slows the
collapse of an overdensity.

In the Einstein-de Sitter universe, `a ∝ t^(2/3)`, `H = 2 / (3 t)` and `4 π G ρ = 2 / (3 t²)`.
A power law `δ ∝ t^n` then solves the growth equation exactly when `n = 2/3` or `n = -1`. The
first is the growing mode `δ ∝ a`, the second the decaying mode `δ ∝ t⁻¹`. So in a
matter-dominated universe perturbations grow only as a power of the scale factor, not
exponentially, and at late times only the growing mode survives.

## ii. Key results

- `GrowthEquation`: the linear growth equation `δ̈ + 2 H δ̇ = 4 π G ρ δ`.
- `growthEquation_einsteinDeSitter_powerLaw_iff`: in the Einstein-de Sitter universe,
  `δ ∝ t^n` solves the growth equation if and only if `n = 2/3` or `n = -1`.
- `growthEquation_einsteinDeSitter_growingMode`: the growing mode `δ ∝ a`.
- `growthEquation_einsteinDeSitter_decayingMode`: the decaying mode `δ ∝ t⁻¹`.

## iii. Table of contents

- A. The linear growth equation
- B. Growth in the Einstein-de Sitter universe

## iv. References

* D. Tong, Lectures on Cosmology, Section 3.1.4, pages 141-142,
  https://davidtong.org/pdfs/teaching/cosmology/cosmo3.pdf#page=14 [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology.FLRW.LinearGrowth

open Real Time FriedmannEquation

/-!

## A. The linear growth equation

-/

/-- The linear growth equation `δ̈ + 2 H δ̇ = 4 π G ρ δ` at time `t` for the density contrast `δ`
  of pressureless matter with mean density `ρ`, in an FLRW universe with scale factor `a`. Like
  `FirstOrderFriedmann`, it takes the scale factor and density as plain functions of time. -/
def GrowthEquation (a δ ρ : Time → ℝ) (G : ℝ) (t : Time) : Prop :=
  ∂ₜ (∂ₜ δ) t + 2 * hubbleConstant a t * ∂ₜ δ t = 4 * π * G * ρ t * δ t

/-!

## B. Growth in the Einstein-de Sitter universe

-/

/-- In a matter-dominated (Einstein-de Sitter) universe, a density contrast growing as a power of
  cosmic time, `δ = (t / t₀)^n`, solves the growth equation at `t > 0` only for the exponents of
  the growing mode `n = 2/3` and the decaying mode `n = -1`. Here `ρ = 1 / (6 π G t²)` is the
  Einstein-de Sitter dust density, as in
  `einsteinDeSitterScaleFactor_firstOrderFriedmann`. -/
lemma growthEquation_einsteinDeSitter_powerLaw_iff {t₀ : Time} {G n : ℝ} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    GrowthEquation (einsteinDeSitterScaleFactor t₀) (fun s => (s.val / t₀.val) ^ n)
      (fun s => 1 / (6 * π * G * s.val ^ 2)) G t ↔ n = 2 / 3 ∨ n = -1 := by
  have hx := div_pos ht ht₀
  unfold GrowthEquation einsteinDeSitterScaleFactor
  rw [deriv_deriv_powerLaw ht₀.ne' n ht, deriv_powerLaw ht₀.ne' n ht.ne',
    hubbleConstant_powerLaw ht₀ _ ht, Real.rpow_sub_one hx.ne', Real.rpow_sub_one hx.ne']
  beta_reduce
  have hX : 0 < (t.val / t₀.val) ^ n := rpow_pos_of_pos hx n
  have hπ := pi_pos
  rw [← sub_eq_zero]
  convert_to (t.val / t₀.val) ^ n / t.val ^ 2 * ((n - 2 / 3) * (n + 1)) = 0 ↔ _ using 2
  · field_simp
    ring
  rw [mul_eq_zero, or_iff_right (by positivity), mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- The growing mode: in the Einstein-de Sitter universe the density contrast `δ ∝ a` solves the
  growth equation, so perturbations grow in step with the scale factor. -/
lemma growthEquation_einsteinDeSitter_growingMode {t₀ : Time} {G : ℝ} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    GrowthEquation (einsteinDeSitterScaleFactor t₀) (einsteinDeSitterScaleFactor t₀)
      (fun s => 1 / (6 * π * G * s.val ^ 2)) G t :=
  (growthEquation_einsteinDeSitter_powerLaw_iff ht₀ hG ht).mpr (Or.inl rfl)

/-- The decaying mode: in the Einstein-de Sitter universe the density contrast `δ ∝ t⁻¹` solves
  the growth equation. -/
lemma growthEquation_einsteinDeSitter_decayingMode {t₀ : Time} {G : ℝ} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    GrowthEquation (einsteinDeSitterScaleFactor t₀) (fun s => (s.val / t₀.val) ^ (-1 : ℝ))
      (fun s => 1 / (6 * π * G * s.val ^ 2)) G t :=
  (growthEquation_einsteinDeSitter_powerLaw_iff ht₀ hG ht).mpr (Or.inr rfl)

end Cosmology.FLRW.LinearGrowth
