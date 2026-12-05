/-
Copyright (c) 2026 Ravindu Kannangara. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ravindu Kannangara
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
public import Physlib.Thermodynamics.Temperature.TemperatureUnits

/-!
# Temperature scales

Temperature scales combine a degree size with the reading assigned to absolute zero.

## i. Overview

A `TemperatureUnit` records only the size of one degree, so conversions between such units
preserve absolute zero. A `TemperatureScale` additionally records the numerical reading assigned
to absolute zero. This gives the affine conversions used by Celsius and ordinary Fahrenheit
without changing the existing representation of absolute `Temperature` values.

## ii. Key results

- `TemperatureUnit.convert` converts an absolute temperature between units.
- `TemperatureScale.convert` converts a reading between arbitrary temperature scales.
- `TemperatureScale.convert_convert` proves that successive scale conversions compose.
- `TemperatureScale.absoluteZero_le_convert` proves that physical readings remain physical.
- The Celsius/Fahrenheit conversion lemmas recover their standard exact formulas.

## iii. Table of contents

- A. Conversion between absolute temperature units
- B. Temperature scales
- C. Exact conventional scales
- D. Conversion of scale readings
- E. Celsius and Fahrenheit formulas

## iv. References

* National Institute of Standards and Technology, SI Units - Temperature,
  Temperature Conversion (Exact). [ref: nist_si_temperature]
* National Institute of Standards and Technology, Guide to the SI, Appendix B.9,
  Temperature and Temperature Interval. [ref: nist_si_appendix_b9]

## A. Conversion between absolute temperature units
-/

@[expose] public section

namespace TemperatureUnit

/-- Convert an absolute temperature value from `source` units to `target` units. -/
noncomputable def convert (source target : TemperatureUnit) (T : Temperature) : Temperature :=
  ⟨T.val * (source / target)⟩

/-- The numerical value after conversion is the original value multiplied by the unit ratio. -/
@[simp]
lemma convert_val (source target : TemperatureUnit) (T : Temperature) :
    (convert source target T).val = T.val * (source / target) := rfl

/-- Converting an absolute temperature to the same unit leaves its value unchanged. -/
@[simp]
lemma convert_self (unit : TemperatureUnit) (T : Temperature) :
    convert unit unit T = T := by
  apply Temperature.ext
  simp

/-- Successive absolute-temperature conversions compose through an intermediate unit. -/
lemma convert_convert (source intermediate target : TemperatureUnit) (T : Temperature) :
    convert intermediate target (convert source intermediate T) = convert source target T := by
  apply Temperature.ext
  simp only [convert_val, mul_assoc]
  rw [PositiveRealUnitCore.div_mul_div]

end TemperatureUnit

/-! ## B. Temperature scales -/

/-- A temperature scale, consisting of a degree unit and the reading assigned to absolute zero. -/
structure TemperatureScale where
  /-- The size of one degree on the temperature scale. -/
  unit : TemperatureUnit
  /-- The numerical reading that the temperature scale assigns to absolute zero. -/
  absoluteZero : ℝ

namespace TemperatureScale

/-! ## C. Exact conventional scales -/

/-- The absolute kelvin scale. -/
def kelvin : TemperatureScale := ⟨TemperatureUnit.kelvin, 0⟩

/-- The Rankine scale, whose zero is absolute zero and whose degree size is 5/9 kelvin. -/
noncomputable def rankine : TemperatureScale :=
  ⟨TemperatureUnit.absoluteFahrenheit, 0⟩

/-- The exact magnitude of the Celsius reading at absolute zero. -/
noncomputable def celsiusOffset : ℝ := 27315 / 100

/-- The exact magnitude of the Fahrenheit reading at absolute zero. -/
noncomputable def fahrenheitOffset : ℝ := (9 / 5 : ℝ) * celsiusOffset - 32

/-- The Fahrenheit offset is exactly 459.67 degrees. -/
lemma fahrenheitOffset_eq : fahrenheitOffset = 45967 / 100 := by
  norm_num [fahrenheitOffset, celsiusOffset]

/-- The Celsius scale, whose degree size is one kelvin and whose zero is offset from
absolute zero. -/
noncomputable def celsius : TemperatureScale :=
  ⟨TemperatureUnit.kelvin, -celsiusOffset⟩

/-- The ordinary Fahrenheit scale, whose degree size is 5/9 kelvin. -/
noncomputable def fahrenheit : TemperatureScale :=
  ⟨TemperatureUnit.absoluteFahrenheit, -fahrenheitOffset⟩

/-! ## D. Conversion of scale readings -/

/-- Convert a numerical reading from one temperature scale to another. -/
noncomputable def convert (source target : TemperatureScale) (reading : ℝ) : ℝ :=
  (reading - source.absoluteZero) * ((source.unit / target.unit : NNReal) : ℝ) +
    target.absoluteZero

/-- Converting a reading to the same temperature scale leaves it unchanged. -/
@[simp]
lemma convert_self (scale : TemperatureScale) (reading : ℝ) :
    convert scale scale reading = reading := by
  simp [convert]

/-- Successive temperature-scale conversions compose through an intermediate scale. -/
lemma convert_convert (source intermediate target : TemperatureScale) (reading : ℝ) :
    convert intermediate target (convert source intermediate reading) =
      convert source target reading := by
  simp only [convert, add_sub_cancel_right, mul_assoc]
  rw [PositiveRealUnitCore.div_mul_div_coe]

/-- A reading at or above absolute zero remains so after changing temperature scale. -/
lemma absoluteZero_le_convert (source target : TemperatureScale) (reading : ℝ)
    (hreading : source.absoluteZero ≤ reading) :
    target.absoluteZero ≤ convert source target reading := by
  simp only [convert]
  have hnonneg :
      0 ≤ (reading - source.absoluteZero) *
        ((source.unit / target.unit : NNReal) : ℝ) := by
    positivity
  linarith

/-! ## E. Celsius and Fahrenheit formulas -/

/-- Converting a Celsius reading to kelvin adds the exact Celsius offset. -/
lemma convert_celsius_kelvin (reading : ℝ) :
    convert celsius kelvin reading = reading + celsiusOffset := by
  simp [convert, celsius, kelvin]

/-- Converting a kelvin reading to Celsius subtracts the exact Celsius offset. -/
lemma convert_kelvin_celsius (reading : ℝ) :
    convert kelvin celsius reading = reading - celsiusOffset := by
  simp [convert, celsius, kelvin]
  ring

/-- Converting a Fahrenheit reading to kelvin applies the exact affine conversion. -/
lemma convert_fahrenheit_kelvin (reading : ℝ) :
    convert fahrenheit kelvin reading =
      (reading + fahrenheitOffset) * (5 / 9 : ℝ) := by
  have hratio :
      ((TemperatureUnit.absoluteFahrenheit / TemperatureUnit.kelvin : NNReal) : ℝ) =
        5 / 9 := by
    change ((5 / 9 : ℝ) * 1) / 1 = 5 / 9
    norm_num
  simp [convert, fahrenheit, kelvin, hratio]

/-- Converting a kelvin reading to Fahrenheit applies the exact affine conversion. -/
lemma convert_kelvin_fahrenheit (reading : ℝ) :
    convert kelvin fahrenheit reading =
      reading * (9 / 5 : ℝ) - fahrenheitOffset := by
  have hratio :
      ((TemperatureUnit.kelvin / TemperatureUnit.absoluteFahrenheit : NNReal) : ℝ) =
        9 / 5 := by
    change (1 : ℝ) / ((5 / 9) * 1) = 9 / 5
    norm_num
  simp [convert, fahrenheit, kelvin, hratio, sub_eq_add_neg]

end TemperatureScale
