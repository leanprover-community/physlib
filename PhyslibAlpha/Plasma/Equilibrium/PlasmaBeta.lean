/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
/-!

# The plasma beta

The ratio of the plasma pressure to the magnetic pressure.

## i. Overview

The plasma beta is the ratio of the pressure of a plasma to the magnetic pressure `B² / (2 μ₀)`. It
measures how well a magnetic field confines the plasma, and it determines whether the plasma
changes the field appreciably. The pressure `p`, the field strength `B` and the permeability `μ₀`
of the free space `𝓕` are in SI units, and the plasma beta is dimensionless.

## ii. Key results

- `Plasma.plasmaBeta` : The ratio of pressure to magnetic pressure.
- `Plasma.plasmaBeta_eq_div_magneticPressure` : The plasma beta as a quotient of pressures.

## iii. Table of contents

- A. The definition

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 6.2, equation (6.2.10) on page 196.
  [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, page 29, for the ratio
  of thermal to magnetic energy in Gaussian units. [ref: beresnyak_2023]
-/

@[expose] public section

namespace Plasma

open Electromagnetism

/-!

## A. The definition

-/

/-- The plasma beta `2 μ₀ p / B²`, the ratio of the pressure `p` to the magnetic pressure in a
field of strength `B`. -/
noncomputable def plasmaBeta (𝓕 : FreeSpace) (p B : ℝ) : ℝ := 2 * 𝓕.μ₀ * p / B ^ 2

/-- The plasma beta is the pressure divided by the magnetic pressure `B² / (2 μ₀)`. -/
lemma plasmaBeta_eq_div_magneticPressure (𝓕 : FreeSpace) (p B : ℝ) :
    plasmaBeta 𝓕 p B = p / (B ^ 2 / (2 * 𝓕.μ₀)) := by
  rw [plasmaBeta, div_div_eq_mul_div, mul_comm p]

end Plasma
