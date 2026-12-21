/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Units.WithDim.Energy
public import Physlib.StatisticalMechanics.BoltzmannConstant
public import Physlib.Thermodynamics.Temperature.Basic
/-!

# The temperature of an energy

The temperature at which the thermal energy `k_B T` equals a given energy.

## i. Overview

A temperature `T` and the Boltzmann constant `k_B` give the thermal energy `k_B T`. Conversely an
energy `W ≥ 0` determines the temperature `W / k_B` at which `k_B T = W`. In plasma physics the
symbol `T` often stands for the energy `k_B T`, and its value is quoted in electron volts. This
module converts such an energy into an absolute temperature, and shows that one electron volt
corresponds to a temperature of about 11604.5 kelvin.

The Boltzmann constant is a parameter, as in the inverse temperature `Temperature.β`. The value of
one electron volt in kelvin uses the Boltzmann constant and the electron volt in SI units.

## ii. Key results

- `Temperature.ofEnergy` : The temperature at which `k_B T` equals a given energy.
- `Temperature.kB_mul_ofEnergy` : The thermal energy at that temperature is the given energy.
- `Temperature.ofEnergy_electronVolt_bounds` : One electron volt corresponds to a temperature
  between 11604 and 11605 kelvin.

## iii. Table of contents

- A. The temperature of an energy
- B. The temperature of one electron volt

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 15](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=16),
  which is page 16 of the PDF, for the temperature associated with one electron volt.
  [ref: beresnyak_2023]
-/

@[expose] public section

namespace Temperature

variable (kB : BoltzmannConstant)

/-!

## A. The temperature of an energy

-/

/-- The temperature `W / k_B` at which the thermal energy `k_B T` equals the energy `W`, which must
not be negative. -/
noncomputable def ofEnergy (W : ℝ) (hW : 0 ≤ W) : Temperature :=
  ofRealNonneg (W / kB) (div_nonneg hW kB.val_nonneg)

/-- The temperature of the energy `W` is `W / k_B`. -/
lemma ofEnergy_toReal {W : ℝ} (hW : 0 ≤ W) : (ofEnergy kB W hW : ℝ) = W / kB := rfl

/-- The thermal energy `k_B T` at the temperature of the energy `W` is `W`. -/
@[simp]
lemma kB_mul_ofEnergy {W : ℝ} (hW : 0 ≤ W) : kB * (ofEnergy kB W hW : ℝ) = W := by
  rw [ofEnergy_toReal, mul_div_cancel₀ _ kB.val_pos.ne']

/-- The temperature of a positive energy is positive. -/
lemma ofEnergy_pos {W : ℝ} (hW : 0 < W) : 0 < (ofEnergy kB W hW.le : ℝ) :=
  div_pos hW kB.val_pos

/-- Every temperature `T` is the temperature of its thermal energy `k_B T`. -/
@[simp]
lemma ofEnergy_kB_mul (T : Temperature) :
    ofEnergy kB (kB * T) (mul_nonneg kB.val_nonneg T.val.2) = T := by
  ext
  exact mul_div_cancel_left₀ _ kB.val_pos.ne'

/-!

## B. The temperature of one electron volt

-/

open LTMCTUnitChoices DimEnergy

/-- In SI units the energy of one electron volt is the thermal energy `k_B T` at a temperature
between 11604 and 11605 kelvin. -/
lemma ofEnergy_electronVolt_bounds :
    11604 < (ofEnergy (boltzmannConstant SI) (electronVolt.1 SI).val
        (by norm_num [electronVolt]) : ℝ) ∧
      (ofEnergy (boltzmannConstant SI) (electronVolt.1 SI).val
        (by norm_num [electronVolt]) : ℝ) < 11605 := by
  have hk : ((boltzmannConstant SI).val : ℝ) = 1.380649e-23 := by rw [boltzmannConstant_in_SI]
  rw [ofEnergy_toReal, hk]
  constructor <;> norm_num [electronVolt]

end Temperature
