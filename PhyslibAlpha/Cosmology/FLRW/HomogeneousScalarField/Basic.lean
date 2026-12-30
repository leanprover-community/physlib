/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.Cosmology.FLRW.EnergyConditions
public import Physlib.Cosmology.FLRW.FriedmannSolution
/-!

# A homogeneous scalar field as a cosmic fluid

## i. Overview

Inflation and quintessence models fill the universe with a scalar field `φ` rolling in a potential
`V`. In a homogeneous universe the field depends on cosmic time alone, and it acts as a cosmic
fluid. With `φ` normalised so that `φ̇² / 2` is its kinetic energy per unit volume,

  `ρ c² = φ̇² / 2 + V(φ)`,  `p = φ̇² / 2 - V(φ)`.

The potential pushes and the kinetic term pulls. When the potential dominates the pressure is
negative, and if `φ̇² < V(φ)` the expansion accelerates, as it must during inflation. The pressure
is never negative enough to violate the null energy condition, because `ρ c² + p = φ̇²`.

## ii. Key results

- `HomogeneousScalarField`: a scalar field depending on cosmic time, with its potential.
- `HomogeneousScalarField.toCosmicFluid`: its density and pressure.
- `HomogeneousScalarField.nullEnergyCondition`: it obeys the null energy condition.
- `HomogeneousScalarField.dominantEnergyCondition_iff`: it obeys the dominant energy condition
  exactly when the potential energy is nonnegative.
- `HomogeneousScalarField.deriv_deriv_scaleFactor_pos_iff`: the expansion accelerates exactly when
  `φ̇² < V(φ)`.

## iii. Table of contents

- A. The scalar field and its cosmic fluid
- B. The energy conditions
- C. Accelerated expansion

## iv. References

* D. Tong, Lectures on Cosmology, Section 1.5.3 (The Inflaton Field), pages 71-74,
  https://davidtong.org/pdfs/teaching/cosmology/cosmo.pdf#page=77 [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology

open Real Time FLRW.FriedmannEquation

/-!

## A. The scalar field and its cosmic fluid

-/

/-- A homogeneous scalar field: a real scalar field which depends on cosmic time but not on the
  position in space, together with the potential in which it rolls. It is normalised so that half
  the square of its time derivative is its kinetic energy per unit volume. -/
structure HomogeneousScalarField where
  /-- The value of the field as a function of cosmic time. -/
  φ : Time → ℝ
  /-- The potential energy per unit volume as a function of the value of the field. -/
  V : ℝ → ℝ

namespace HomogeneousScalarField

variable (S : HomogeneousScalarField) (c : SpeedOfLight)

/-- The cosmic fluid of a homogeneous scalar field. Its energy per unit volume `ρ c²` is the sum
  `φ̇² / 2 + V(φ)` of the kinetic and potential terms, and its pressure is their difference
  `φ̇² / 2 - V(φ)`. -/
noncomputable def toCosmicFluid : CosmicFluid where
  ρ t := (∂ₜ S.φ t ^ 2 / 2 + S.V (S.φ t)) / (c : ℝ) ^ 2
  p t := ∂ₜ S.φ t ^ 2 / 2 - S.V (S.φ t)

lemma toCosmicFluid_ρ (t : Time) :
    (S.toCosmicFluid c).ρ t = (∂ₜ S.φ t ^ 2 / 2 + S.V (S.φ t)) / (c : ℝ) ^ 2 := rfl

lemma toCosmicFluid_p (t : Time) :
    (S.toCosmicFluid c).p t = ∂ₜ S.φ t ^ 2 / 2 - S.V (S.φ t) := rfl

/-- The potential cancels in the combination `ρ + p / c² = φ̇² / c²`, which, together with the
  spatial curvature, sets `∂ₜ H` in the Friedmann equations. -/
lemma density_add_pressure (t : Time) :
    (S.toCosmicFluid c).ρ t + (S.toCosmicFluid c).p t / (c : ℝ) ^ 2 =
      ∂ₜ S.φ t ^ 2 / (c : ℝ) ^ 2 := by
  rw [toCosmicFluid_ρ, toCosmicFluid_p]
  ring

/-- The combination `ρ + 3 p / c² = 2 (φ̇² - V(φ)) / c²`, which is the source of `∂ₜ ∂ₜ a` in the
  Friedmann equations. -/
lemma density_add_three_mul_pressure (t : Time) :
    (S.toCosmicFluid c).ρ t + 3 * (S.toCosmicFluid c).p t / (c : ℝ) ^ 2 =
      2 * (∂ₜ S.φ t ^ 2 - S.V (S.φ t)) / (c : ℝ) ^ 2 := by
  rw [toCosmicFluid_ρ, toCosmicFluid_p]
  ring

/-- At an instant at which `φ̇ = 0` the scalar field has the pressure `p = -ρ c²` of vacuum
  energy. -/
lemma pressure_eq_neg_density_of_deriv_eq_zero {t : Time} (h : ∂ₜ S.φ t = 0) :
    (S.toCosmicFluid c).p t = -(S.toCosmicFluid c).ρ t * (c : ℝ) ^ 2 := by
  have hc := c.val_ne_zero
  rw [toCosmicFluid_ρ, toCosmicFluid_p, h]
  field_simp
  ring

/-!

## B. The energy conditions

-/

/-- A homogeneous scalar field obeys the null energy condition for every potential, because
  `ρ c² + p = φ̇²`. So it cannot act as phantom energy. -/
lemma nullEnergyCondition (t : Time) : (S.toCosmicFluid c).NullEnergyCondition c t := by
  rw [CosmicFluid.NullEnergyCondition, density_add_pressure]
  positivity

/-- A homogeneous scalar field obeys the dominant energy condition at a time exactly when its
  potential energy is nonnegative there. -/
lemma dominantEnergyCondition_iff (t : Time) :
    (S.toCosmicFluid c).DominantEnergyCondition c t ↔ 0 ≤ S.V (S.φ t) := by
  have hc : 0 < (c : ℝ) ^ 2 := pow_pos c.val_pos 2
  rw [CosmicFluid.DominantEnergyCondition, toCosmicFluid_ρ, toCosmicFluid_p,
    div_mul_cancel₀ _ hc.ne', abs_le]
  constructor
  · rintro ⟨-, -, h⟩
    linarith
  · intro h
    exact ⟨by positivity, by nlinarith [sq_nonneg (∂ₜ S.φ t)], by linarith⟩

/-!

## C. Accelerated expansion

-/

variable {S c}

/-- In a universe filled with a homogeneous scalar field, without cosmological constant, the
  expansion accelerates exactly when the potential dominates the kinetic term, `φ̇² < V(φ)`. -/
lemma deriv_deriv_scaleFactor_pos_iff {U : FLRW} {G : ℝ}
    (h : U.FriedmannSolution (S.toCosmicFluid c) 0 G c) (hG : 0 < G) {t : Time} (ht : t ∈ U.I) :
    0 < ∂ₜ (∂ₜ U.a) t ↔ ∂ₜ S.φ t ^ 2 < S.V (S.φ t) := by
  rw [h.deriv_deriv_scaleFactor_pos_iff hG ht, density_add_three_mul_pressure,
    div_lt_iff₀ (pow_pos c.val_pos 2), zero_mul]
  constructor <;> intro _ <;> linarith

end HomogeneousScalarField

end Cosmology
