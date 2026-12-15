/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.Units.WithDim.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reduced Planck mass

Represent the gravitational mass scale in arbitrary units.

## i. Overview

The reduced Planck mass is the Planck mass divided by √(8π). In units with
ℏ = c = 1 its square is the coefficient of R/2 in the Einstein action.

## ii. Key results

- `ReducedPlanckMass` carries a positive value of mass dimension one.
- `reducedPlanckMass_in_SI` gives the central value in kilograms.

## iii. Table of contents

- A. The type
- B. Instances
- C. Positivity
- D. The dimension
- E. The value in our world

## iv. References

- NIST, [CODATA 2022](https://physics.nist.gov/cuu/Constants/Table/allascii.txt),
  entry “Planck mass”, 2.176434(24) × 10⁻⁸ kg. [ref: codata2022Planck]
-/

@[expose] public noncomputable section

open Dimension UnitDependent LTMCTUnitChoices CarriesDimension

/-!
## A. The type
-/

/-- Reduced Planck mass in a chosen system of units. -/
structure ReducedPlanckMass where
  /-- Numerical value of the mass. -/
  val : ℝ
  pos : 0 < val

namespace ReducedPlanckMass

/-!
## B. Instances
-/

instance instPositiveRealUnitCore : PositiveRealUnitCore ReducedPlanckMass where
  val := ReducedPlanckMass.val
  pos := ReducedPlanckMass.pos
  ofVal := fun r hr => ⟨r, hr⟩
  val_ofVal := by intros; rfl
  ofVal_val := by intro x; cases x; rfl

instance : Coe ReducedPlanckMass ℝ := ⟨ReducedPlanckMass.val⟩

@[simp]
lemma positiveRealUnitCore_val (M : ReducedPlanckMass) : PositiveRealUnitCore.val M = M.val := rfl

/-!
## C. Positivity
-/

@[simp] lemma val_pos (M : ReducedPlanckMass) : 0 < (M : ℝ) := M.pos

@[simp] lemma val_nonneg (M : ReducedPlanckMass) : 0 ≤ (M : ℝ) := M.pos.le

@[simp] lemma val_ne_zero (M : ReducedPlanckMass) : (M : ℝ) ≠ 0 := M.pos.ne'

lemma sq_pos (M : ReducedPlanckMass) : 0 < (M : ℝ) ^ 2 := pow_pos M.pos 2

/-!
## D. The dimension
-/

/-- The reduced Planck mass has dimension M. -/
instance instHasDim : HasDim ReducedPlanckMass where
  d := M𝓭

end ReducedPlanckMass

/-!
## E. The value in our world
-/

/-- Reduced Planck mass, 2.176434 × 10⁻⁸ / √(8π) kg using the CODATA 2022 central value. -/
def reducedPlanckMass : Dimensionful ReducedPlanckMass :=
  toDimensionful SI ⟨2.176434e-8 / Real.sqrt (8 * Real.pi), by positivity⟩

@[simp]
lemma reducedPlanckMass_in_SI :
    reducedPlanckMass SI = ⟨2.176434e-8 / Real.sqrt (8 * Real.pi), by positivity⟩ :=
  toDimensionful_apply_self SI _
