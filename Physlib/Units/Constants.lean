/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li
-/
module

public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import Physlib.Relativity.SpeedOfLight
public import Physlib.StatisticalMechanics.BoltzmannConstant
import Mathlib.Tactic.FieldSimp
/-!

# Physical constants

An index of the physical constants in Physlib, and the format of their files.

## i. Overview

Each constant has its own file, which this module imports. Use these constants instead of defining
new ones or writing out their values: a result in any units takes the type, such as
`c : SpeedOfLight`, and the value in our world is `speedOfLight`. A new constant gets a file in the
format of section A, an import above, a row in the table below and an `example` in section B.

## ii. Key results

| Constant | Dimension | Value in SI units |
|---|---|---|
| `speedOfLight` | `L T⁻¹` | `299792458 m s⁻¹`, exact |
| `gravitationalConstant` | `L³ M⁻¹ T⁻²` | `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`, CODATA 2022 |
| `boltzmannConstant` | `M L² T⁻² Θ⁻¹` | `1.380649 × 10⁻²³ J K⁻¹`, exact |

The speed of light and the Boltzmann constant have exact SI values, while Newton's gravitational
constant is measured against them.

Not yet in this format: `Constants.h`, `Constants.ℏ` and `ChargeUnit.elementaryCharge`.

- `exists_units_constants_eq_one` : There are Planck units for `c`, `G` and the Boltzmann
  constant, with these three constants equal to `1`.

## iii. Table of contents

- A. The format of a constant
- B. Checked values
- C. Planck units

## iv. References

* The defining constants of the SI. [ref: bipm_si_brochure_2019]
* P. J. Mohr, D. B. Newell, B. N. Taylor, and E. Tiesinga, *CODATA Recommended Values of the
  Fundamental Physical Constants: 2022*, *Reviews of Modern Physics* 97(2), 025002 (2025),
  "Newtonian constant of gravitation" entry (https://physics.nist.gov/cgi-bin/cuu/Value?bg).
  [ref: CODATA2022]

## A. The format of a constant

The file of a constant with type `X` and value `x` has these sections, as in
`Physlib/Relativity/SpeedOfLight.lean`.

| Section | Contents |
|---|---|
| A. The type | `structure X` with fields `val : ℝ` and `pos : 0 < val` |
| B. Instances | `X.instPositiveRealUnitCore`, `Coe X ℝ`, `X.positiveRealUnitCore_val` |
| C. Positivity | `X.val_pos`, `X.val_nonneg`, `X.val_ne_zero` |
| D. The dimension | `X.instHasDim` |
| E. The value in our world | `x : Dimensionful X` and `x_in_SI` |
| F. Specific to this constant | Optional, for example `One` or other forms of the constant |

The value `x` is `X` in lower camel case, defined by `toDimensionful SI`, and `x_in_SI` is proved by
`toDimensionful_apply_self`. The docstring of `x` gives the number with its SI unit, followed by
`exact` or, for a measured constant, the CODATA edition.

-/

@[expose] public section

open NNReal Dimension LTMCTUnitChoices

/-!

## B. Checked values

One `example` for each row of the table, giving the dimension and the value in SI units. Lean
checks these against the definitions; it does not read the table.

-/

example : dim SpeedOfLight = L𝓭 * T𝓭⁻¹ ∧ (speedOfLight SI).val = 299792458 := ⟨rfl, by simp⟩

example : dim GravitationalConstant = L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹ ∧
    (gravitationalConstant SI).val = 6.67430e-11 := ⟨rfl, by simp⟩

example : dim BoltzmannConstant = M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * Θ𝓭⁻¹ ∧
    (boltzmannConstant SI).val = 1.380649e-23 := ⟨rfl, by simp⟩

TODO "Define `SI` from the defining constants, as the SI itself has been defined since 2019: the
  units in which the caesium frequency, the speed of light, the Planck constant, the elementary
  charge and the Boltzmann constant take their exact values. The values in our world, such as
  `speedOfLight` and `boltzmannConstant`, are currently defined the other way round, from `SI`."

/-!

## C. Planck units

Planck units are units in which `c`, `ℏ`, `G` and `k_B` are all `1`. The lemma below constructs
a partial Planck unit system: it sets `c`, `G` and `k_B` to `1`, but does not cover `ℏ`.
Constants with independent dimensions can always be `1` together, while constants with dependent
dimensions can only if their dimensionless ratios are `1`. So the lemma does not extend to every
constant: `h` cannot join `ℏ`, and the electron mass cannot join `c`, `ℏ` and `G`.

-/

/-- There are units in which the speed of light, Newton's gravitational constant, and the
Boltzmann constant are all `1`. This gives a partial Planck unit system: the reduced Planck
constant `ℏ` is not set to `1`. -/
lemma exists_units_constants_eq_one : ∃ u : LTMCTUnitChoices,
    (speedOfLight u).val = 1 ∧ (gravitationalConstant u).val = 1 ∧
      (boltzmannConstant u).val = 1 := by
  have hdiv : ∀ {U : Type} [PositiveRealUnitCore U] (x : U) (r : ℝ) (hr : 0 < r),
      ((x / PositiveRealUnitCore.scale r x hr : ℝ≥0) : ℝ) = 1 / r := by
    intro U _ x r hr
    rw [PositiveRealUnitCore.self_div_scale]
    rfl
  let c := (speedOfLight SI).val
  let G := (gravitationalConstant SI).val
  let kB := (boltzmannConstant SI).val
  have hc : 0 < (speedOfLight SI).val := (speedOfLight SI).pos
  have hG : 0 < (gravitationalConstant SI).val := (gravitationalConstant SI).pos
  have hkB : 0 < (boltzmannConstant SI).val := (boltzmannConstant SI).pos
  let u : LTMCTUnitChoices := {SI with
    length := PositiveRealUnitCore.scale c LengthUnit.meters hc
    mass := PositiveRealUnitCore.scale (c ^ 3 / G) MassUnit.kilograms
      (div_pos (pow_pos hc 3) hG)
    temperature := PositiveRealUnitCore.scale (c ^ 3 / G * c ^ 2 / kB)
      TemperatureUnit.kelvin
      (div_pos (mul_pos (div_pos (pow_pos hc 3) hG) (pow_pos hc 2)) hkB)}
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [speedOfLight.2 SI u, ← SpeedOfLight.positiveRealUnitCore_val,
      PositiveRealUnitCore.val_units_smul]
    rw [show dim SpeedOfLight = L𝓭 * T𝓭⁻¹ from rfl]
    dsimp only [u, c, G, kB]
    simp only [SpeedOfLight.positiveRealUnitCore_val, dimScaleUnits_coe, map_mul, map_inv,
      NNReal.coe_mul, NNReal.coe_inv, dimScale_L𝓭, dimScale_T𝓭, SI_length, SI_time, hdiv,
      PositiveRealUnitCore.div_self, NNReal.coe_one]
    field_simp [ne_of_gt hc]
  · rw [gravitationalConstant.2 SI u, ← GravitationalConstant.positiveRealUnitCore_val,
      PositiveRealUnitCore.val_units_smul]
    rw [show dim GravitationalConstant =
      L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹ from rfl]
    dsimp only [u, c, G, kB]
    simp only [GravitationalConstant.positiveRealUnitCore_val, dimScaleUnits_coe, map_mul, map_inv,
      NNReal.coe_mul, NNReal.coe_inv, dimScale_L𝓭, dimScale_M𝓭, dimScale_T𝓭, SI_length, SI_mass,
      SI_time, hdiv, PositiveRealUnitCore.div_self, NNReal.coe_one]
    field_simp [ne_of_gt hc, ne_of_gt hG]
  · rw [boltzmannConstant.2 SI u, ← BoltzmannConstant.positiveRealUnitCore_val,
      PositiveRealUnitCore.val_units_smul]
    rw [show dim BoltzmannConstant =
      M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * Θ𝓭⁻¹ from rfl]
    dsimp only [u, c, G, kB]
    simp only [BoltzmannConstant.positiveRealUnitCore_val, dimScaleUnits_coe, map_mul, map_inv,
      NNReal.coe_mul, NNReal.coe_inv, dimScale_L𝓭, dimScale_T𝓭, dimScale_M𝓭, dimScale_Θ𝓭,
      SI_length, SI_time, SI_mass, SI_temperature, hdiv, PositiveRealUnitCore.div_self,
      NNReal.coe_one]
    field_simp [ne_of_gt hc, ne_of_gt hG, ne_of_gt hkB]
