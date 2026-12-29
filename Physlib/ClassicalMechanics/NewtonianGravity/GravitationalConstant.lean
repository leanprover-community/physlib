/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic

/-!

# The Gravitational Constant

Newton's gravitational constant `G`, in the format of `Physlib/Units/Constants.lean`.

## i. Overview

Newton's gravitational constant `G` has the dimension `L³ M⁻¹ T⁻²`, and its SI value is the
CODATA 2022 recommended value `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`. Section F adds the instance of one
(for geometric and Planck units) and the gravitational constant as a dimensioned quantity.

## ii. Key results

- `GravitationalConstant` : Newton's gravitational constant in a chosen but arbitrary system of
  units.
- `GravitationalConstant.instHasDim` : The dimension `L³ M⁻¹ T⁻²` of `G`.
- `gravitationalConstant`, `gravitationalConstant_in_SI` : Newton's gravitational constant in our
  world, `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²` (CODATA 2022).
- `GravitationalConstant.toWithDim`, `GravitationalConstant.toWithDim_scaleUnit` : The
  gravitational constant as a quantity carrying dimension `L³ M⁻¹ T⁻²` and its consistency under
  changes of units.

## iii. Table of contents

- A. The type
- B. Instances
- C. Positivity
- D. The dimension
- E. The value in our world
- F. Specific to the gravitational constant
  - F.1. The instance of one
  - F.2. As a dimensioned quantity

## iv. References

* P. J. Mohr, D. B. Newell, B. N. Taylor, and E. Tiesinga, *CODATA Recommended Values of the
  Fundamental Physical Constants: 2022*, *Reviews of Modern Physics* 97(2), 025002 (2025),
  "Newtonian constant of gravitation" entry (https://physics.nist.gov/cgi-bin/cuu/Value?bg).
  [ref: CODATA2022]
* R. M. Wald, *General Relativity* (1984), App. F. [ref: wald_1984_general_relativity]
-/

@[expose] public section

open Dimension UnitDependent LTMCTUnitChoices CarriesDimension
open scoped NNReal

/-!

## A. The type

Following `Physlib/Units/Constants.lean`, `GravitationalConstant` packages a positive real value
representing Newton's constant in an arbitrary choice of units.

-/

/-- Newton's universal gravitational constant `G`, in a chosen but arbitrary system of units. -/
structure GravitationalConstant where
  /-- The underlying numerical value of the gravitational constant. -/
  val : ℝ
  /-- Positivity of the gravitational constant in any valid unit system. -/
  pos : 0 < val

namespace GravitationalConstant

/-!

## B. Instances

Unit-scaling and real-value coercion instances for `GravitationalConstant`.

-/

instance instPositiveRealUnitCore : PositiveRealUnitCore GravitationalConstant where
  val := GravitationalConstant.val
  pos := GravitationalConstant.pos
  ofVal := fun r hr => ⟨r, hr⟩
  val_ofVal := by intros; rfl
  ofVal_val := by intro x; cases x; rfl

instance : Coe GravitationalConstant ℝ := ⟨GravitationalConstant.val⟩

@[simp]
lemma positiveRealUnitCore_val (G : GravitationalConstant) :
    PositiveRealUnitCore.val G = G.val := rfl

/-!

## C. Positivity

Basic positivity, nonnegativity, and nonvanishing lemmas for the numerical value of the
gravitational constant in any unit system.

-/

@[simp]
lemma val_pos (G : GravitationalConstant) : 0 < (G : ℝ) := G.pos

@[simp]
lemma val_nonneg (G : GravitationalConstant) : 0 ≤ (G : ℝ) := le_of_lt G.pos

@[simp]
lemma val_ne_zero (G : GravitationalConstant) : (G : ℝ) ≠ 0 := ne_of_gt G.pos

/-!

## D. The dimension

Newton's constant carries the dimension `L³ M⁻¹ T⁻²`, matching `G M / r²` having the dimension of
acceleration.

-/

/-- Newton's gravitational constant has the dimension `L³ M⁻¹ T⁻²`. -/
instance instHasDim : HasDim GravitationalConstant where
  d := L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹

end GravitationalConstant

/-!

## E. The value in our world

The SI value is fixed from the CODATA 2022 recommended value `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`.

-/

/-- Newton's gravitational constant in our world, `6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`, CODATA 2022. -/
noncomputable def gravitationalConstant : Dimensionful GravitationalConstant :=
  toDimensionful SI ⟨6.67430e-11, by norm_num⟩

/-- In SI units, `gravitationalConstant` takes the CODATA 2022 value
`6.67430 × 10⁻¹¹ m³ kg⁻¹ s⁻²`. -/
@[simp]
lemma gravitationalConstant_in_SI :
    gravitationalConstant SI = ⟨6.67430e-11, by norm_num⟩ :=
  toDimensionful_apply_self SI _

namespace GravitationalConstant

/-!

## F. Specific to the gravitational constant

### F.1. The instance of one

We define the instance of one for `GravitationalConstant` to be the gravitational constant equal to
`1`, corresponding to geometric or Planck units.

-/

instance : One GravitationalConstant := ⟨1, Real.zero_lt_one⟩

@[simp]
lemma val_one : (1 : GravitationalConstant).val = 1 := rfl

/-!

### F.2. As a dimensioned quantity

Embedding `GravitationalConstant` into `WithDim` relates unit scaling directly to the dimensional
scale factor of `L³ M⁻¹ T⁻²`.

-/

/-- Newton's gravitational constant as a quantity carrying the dimension `L³ M⁻¹ T⁻²` in
nonnegative real values. -/
def toWithDim (G : GravitationalConstant) :
    WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ≥0 :=
  ⟨⟨G.val, le_of_lt G.pos⟩⟩

/-- The underlying real value of the dimensioned gravitational constant agrees with its numerical
value. -/
@[simp]
lemma toWithDim_val (G : GravitationalConstant) : (G.toWithDim.val : ℝ) = G.val := rfl

/-- The gravitational constant as a dimensioned quantity is positive. -/
@[simp]
lemma toWithDim_val_pos (G : GravitationalConstant) : 0 < G.toWithDim.val :=
  NNReal.coe_pos.mp G.val_pos

/-- Changing unit systems from `u1` to `u2` multiplies the numerical value of `G` by the
dimensional scale factor of `L³ M⁻¹ T⁻²`. -/
@[simp]
lemma scaleUnit_val (G : GravitationalConstant) (u1 u2 : LTMCTUnitChoices) :
    (scaleUnit u1 u2 G).val =
      (u1.dimScale u2 (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) : ℝ) * G.val := rfl

/-- Changing units from `u1` to `u2` before or after treating `G` as a dimensioned quantity gives
the same result. -/
@[simp]
lemma toWithDim_scaleUnit (G : GravitationalConstant) (u1 u2 : LTMCTUnitChoices) :
    (scaleUnit u1 u2 G).toWithDim = scaleUnit u1 u2 G.toWithDim := by
  refine WithDim.ext _ _ ?_
  simp only [toWithDim, WithDim.scaleUnit_val, scaleUnit_val]
  rfl

end GravitationalConstant
