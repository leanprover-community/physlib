/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import PhyslibAlpha.Relativity.General.Einstein.ComponentEquation

/-!

# The Einstein trace equation

The four-dimensional relation between scalar curvature and matter is independent of units.

## i. Overview

In four spacetime dimensions the metric traces of the Einstein tensor and the metric are
`-R` and `4`. The contracted field equation therefore reads `-R + 4 Λ = (8 π G / c⁴) T`.
The scalar curvature `R` and the cosmological constant `Λ` have dimension `L⁻²`. The
stress-energy trace `T` has the dimension of pressure, `M L⁻¹ T⁻²`.

The metric trace is dimensionless. We can therefore apply the unit conversion for one
component to the contracted quantities by taking the metric dimension to be `1`.

## ii. Key results

- `EinsteinTraceEquation` expresses the scalar curvature in terms of matter and the
  cosmological constant.
- `einsteinTraceEquation_isDimensionallyCorrect` proves that a change of units preserves
  the scalar equation.

## iii. Table of contents

- A. Scalar curvature and the stress-energy trace

## iv. References

* S. M. Carroll, *Lecture Notes on General Relativity* (1997), chapter 4,
  [equation (4.52)](https://arxiv.org/pdf/gr-qc/9712019#page=119) and
  [equation (4.74)](https://arxiv.org/pdf/gr-qc/9712019#page=125). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open Dimension UnitDependent

/-! ## A. Scalar curvature and the stress-energy trace -/

/-- The scalar trace equation `R = 4 Λ - (8 π G / c⁴) T` relates the scalar curvature `R`
to the cosmological constant `Λ` and the stress-energy trace `T`, which has the dimension
of pressure. The coupling uses Newton's constant `G` and the speed of light `c`. -/
def EinsteinTraceEquation (R Λ : WithDim (L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (G : WithDim (L𝓭 * L𝓭 * L𝓭 * M𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ) (c : SpeedOfLight)
    (T : WithDim (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ) : Prop :=
  R.val = 4 * Λ.val - 8 * Real.pi * G.val / (c : ℝ) ^ 4 * T.val

/-- The trace equation holds in one system of units exactly when it holds in every system. -/
lemma einsteinTraceEquation_isDimensionallyCorrect :
    IsDimensionallyCorrect EinsteinTraceEquation := by
  intro u v
  funext R Λ G c T
  have ht := congrArg (fun f => f ⟨-R.val⟩ ⟨4⟩ Λ G c ⟨T.val⟩)
    (einsteinComponentEquation_isDimensionallyCorrect 1 u v)
  have rearrange (r l t : ℝ) : -r + l * 4 = t ↔ r = 4 * l - t := by
    rw [neg_add_eq_sub, mul_comm l, sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
  simpa only [scaleUnit_apply_fun, scaleUnit_apply_fun_left, EinsteinTraceEquation,
    EinsteinComponentEquation, WithDim.scaleUnit_val, map_mul, map_one, one_mul, one_smul,
    smul_neg, rearrange] using ht

end GeneralRelativity
