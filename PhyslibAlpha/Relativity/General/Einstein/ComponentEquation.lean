/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Physlib.Relativity.SpeedOfLight

/-!

# Units of an Einstein field equation component

The Einstein field equation for a fixed pair of covariant indices is independent of units.

## i. Overview

Metric components in a single chart can have different dimensions. For a fixed index pair,
let `D` be the dimension of the metric component. The corresponding Einstein tensor component
has dimension `D L⁻²` and the stress-energy component has dimension `D M L⁻¹ T⁻²`.
Multiplication by `8 π G / c⁴` converts the latter to `D L⁻²`, the dimension of both terms on
the curvature side of the field equation.

The dimension `D` is an input to the relation. The indices and the chart stay fixed during a
change of units.

## ii. Key results

- `EinsteinComponentEquation` relates the three components for a given metric dimension.
- `einsteinComponentEquation_isDimensionallyCorrect` proves that the relation is invariant
  under a change of units for every such dimension.

## iii. Table of contents

- A. A single component in arbitrary units

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity* (1997), chapter 4,
  [equation (4.52)](https://arxiv.org/pdf/gr-qc/9712019#page=119) and
  [equation (4.74)](https://arxiv.org/pdf/gr-qc/9712019#page=125). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open Dimension UnitDependent LTMCTUnitChoices

/-! ## A. A single component in arbitrary units -/

/-- For metric component `g` of dimension `D`, the Einstein component `E` and stress-energy
component `T` satisfy `E + Λ g = (8 π G / c⁴) T`, where `Λ` is the cosmological constant,
`G` is Newton's constant and `c` is the speed of light. -/
def EinsteinComponentEquation (D : Dimension LTMCTDimensionBase)
    (E : WithDim (D * (L𝓭⁻¹ * L𝓭⁻¹)) ℝ) (g : WithDim D ℝ) (Λ : WithDim (L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (c : SpeedOfLight)
    (T : WithDim (D * (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹)) ℝ) : Prop :=
  E.val + Λ.val * g.val = 8 * Real.pi * G.val / (c : ℝ) ^ 4 * T.val

/-- The component equation is invariant under changes of units for any metric dimension. -/
lemma einsteinComponentEquation_isDimensionallyCorrect (D : Dimension LTMCTDimensionBase) :
    IsDimensionallyCorrect (EinsteinComponentEquation D) := by
  intro u v
  funext E g Λ G c T
  simp only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, EinsteinComponentEquation,
    WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul, SpeedOfLight.scaleUnit_val,
    eq_iff_iff, map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv]
  have h (d : Dimension LTMCTDimensionBase) : (v.dimScale u d : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (dimScale_ne_zero v u d)
  field_simp [h]

end GeneralRelativity
