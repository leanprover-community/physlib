/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Physlib.Relativity.SpeedOfLight

/-!

# The Einstein gravitational coupling

The coupling `κ = 8 π G / c⁴` converts stress-energy to curvature in the Einstein field equation.

## i. Overview

Newton's constant `G` has dimension `L³ M⁻¹ T⁻²` and the speed of light `c` has dimension
`L T⁻¹`. Their combination `8 π G / c⁴` therefore has dimension `L⁻¹ M⁻¹ T²`. Multiplying a
pressure by this coupling gives an inverse area, the dimension of scalar curvature.

The field equation and its trace use the same coupling. The formula allows `G = 0`.
Cancelling the coupling to recover information about the source requires `G ≠ 0`.

## ii. Key results

- `einsteinCoupling` gives the dimensioned coupling from `G` and `c`.
- `einsteinCoupling_val_ne_zero` permits cancellation when Newton's constant is nonzero.
- `einsteinCoupling_scaleUnit` and `einsteinCoupling_isDimensionallyCorrect` show that
  computing the coupling commutes with a change of units.

## iii. Table of contents

- A. Coupling between matter and curvature
- B. Changes of units

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity* (1997), chapter 4,
  [equation (4.52)](https://arxiv.org/pdf/gr-qc/9712019#page=119). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open Dimension UnitDependent LTMCTUnitChoices

/-! ## A. Coupling between matter and curvature -/

/-- The Einstein gravitational coupling `κ = 8 π G / c⁴` in the units of Newton's constant
`G` and the speed of light `c`. -/
noncomputable def einsteinCoupling (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (c : SpeedOfLight) : WithDim (L𝓭⁻¹ * M𝓭⁻¹ * T𝓭 * T𝓭) ℝ :=
  ⟨8 * Real.pi * G.val / (c : ℝ) ^ 4⟩

variable {G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ} {c : SpeedOfLight}

/-- The numerical factor multiplying the stress-energy components in the field equation. -/
lemma einsteinCoupling_val :
    (einsteinCoupling G c).val = 8 * Real.pi * G.val / (c : ℝ) ^ 4 := rfl

/-- A nonzero Newton's constant gives a nonzero coupling to matter. -/
lemma einsteinCoupling_val_ne_zero (hG : G.val ≠ 0) : (einsteinCoupling G c).val ≠ 0 := by
  rw [einsteinCoupling_val]
  exact div_ne_zero (mul_ne_zero (by positivity) hG) (pow_ne_zero _ c.val_ne_zero)

/-! ## B. Changes of units -/

/-- Converting Newton's constant and the speed of light to new units before computing the
Einstein coupling gives the same result as converting the coupling itself. -/
lemma einsteinCoupling_scaleUnit (u v : LTMCTUnitChoices) :
    einsteinCoupling (scaleUnit u v G) (scaleUnit u v c) =
      scaleUnit u v (einsteinCoupling G c) := by
  apply WithDim.ext
  simp only [einsteinCoupling_val, WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul,
    SpeedOfLight.scaleUnit_val, map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv]
  have h (d : Dimension LTMCTDimensionBase) : (u.dimScale v d : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (dimScale_ne_zero u v d)
  field_simp [h]

/-- The Einstein coupling is a dimensionally correct function of Newton's constant and
the speed of light. -/
lemma einsteinCoupling_isDimensionallyCorrect : IsDimensionallyCorrect einsteinCoupling := by
  intro u v
  funext G c
  simp only [scaleUnit_apply_fun, einsteinCoupling_scaleUnit, scaleUnit_symm_apply]

end GeneralRelativity
