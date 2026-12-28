/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Physlib.Units.WithDim.Basic
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
import Mathlib.Tactic.Linarith

/-!

# MOND as a field theory: the AQUAL action and its field equation

The Bekenstein-Milgrom AQUAL action density, its field equation residual, and the MOND
field-theory data.

## i. Overview

This module states the Bekenstein-Milgrom AQUAL action and the modified Poisson equation it is
meant to produce. The action and field equation are recorded as data on the same footing.

Deriving the field equation from the action is variational calculus and is not formalised here:
the free function of the action and the interpolating function of the equation are kept as
separate data, related by an explicit hypothesis in the paper.

## ii. Key results

- `aqualActionDensity` : the AQUAL Lagrangian density at a point.
- `aqualFieldResidual` : `div (μ grad φ) - 4 π G ρ`, as a supplied divergence.
- `IsAqualSolution` : the field equation holds at a point.
- `aqualFieldResidual_eq_zero_iff` : vanishing of the residual is the AQUAL field equation.
- `MondFieldTheory`, `MondFieldTheory.actionDensity`, `MondFieldTheory.fieldResidual` : the MOND
  field-theory parameters and its action density and field residual.

## iii. Table of contents

- A. The AQUAL action and field equation
- B. The MOND field-theory data

## iv. References

* Jacob Bekenstein and Mordehai Milgrom, *Does the Missing Mass Problem Signal the Breakdown of
  Newtonian Gravity?*, *The Astrophysical Journal* 286, pp. 7-14 (1984), Sec. II
  (https://doi.org/10.1086/162570). [ref: BekensteinMilgrom1984]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
-/

@[expose] public section

namespace GeneralRelativity.Modified

open Dimension
open GeneralRelativity.Modified.Common

/-!

## A. The AQUAL action and field equation

The AQUAL field equation is the modified Poisson equation of Bekenstein and Milgrom. The
divergence of the interpolating function times the scalar gradient is supplied as data; the
residual compares it with the Newtonian source.

-/

/-- The AQUAL field equation `div (μ (|grad φ| / a0) grad φ) = 4 π G ρ` as a residual, with the
divergence supplied. -/
noncomputable def aqualFieldResidual (G : GravitationalConstant) (rho divMuGrad : ℝ) : ℝ :=
  divMuGrad - 4 * Real.pi * (G : ℝ) * rho

/-- The AQUAL action density
`-(a0^2 / (8 π G)) F(|grad φ|^2 / a0^2) - ρ φ` at a point. The MOND acceleration scale `a0`, the
free function `F` and the field value `φ` are supplied. -/
noncomputable def aqualActionDensity (a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (G : GravitationalConstant) (F : ℝ → ℝ)
    (rho phi : ℝ) (gradPhi : Fin 3 → ℝ) : ℝ :=
  -(a0.val ^ 2 / (8 * Real.pi * (G : ℝ))) * F ((∑ i : Fin 3, gradPhi i ^ 2) / a0.val ^ 2)
    - rho * phi

/-- A point at which the AQUAL field equation holds. -/
structure IsAqualSolution (G : GravitationalConstant) (rho divMuGrad : ℝ) : Prop where
  /-- The field equation residual vanishes. -/
  field_eq : aqualFieldResidual G rho divMuGrad = 0

/-- The AQUAL residual vanishes exactly when the divergence equals the Newtonian source
`4 π G ρ`. -/
lemma aqualFieldResidual_eq_zero_iff (G : GravitationalConstant) (rho divGrad : ℝ) :
    aqualFieldResidual G rho divGrad = 0 ↔ divGrad = 4 * Real.pi * (G : ℝ) * rho := by
  simp only [aqualFieldResidual]
  constructor <;> intro h <;> linarith

/-!

## B. The MOND field-theory data

A `MondFieldTheory` packages the MOND acceleration scale, Newton's constant, and the interpolating
and free functions of the action and field equation.

-/

/-- The data of MOND as a field theory: the MOND acceleration scale `a0`, Newton's constant `G`,
the interpolating function of the field equation and the free function of the action. The two
functions are kept as separate data, as the paper does. -/
structure MondFieldTheory where
  /-- The MOND acceleration scale `a0`, of dimension `L T⁻²`. -/
  a0 : WithDim (L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ
  /-- Newton's constant `G`. -/
  G : GravitationalConstant
  /-- The interpolating function of the field equation. -/
  mu : ℝ → ℝ
  /-- The free function of the action. -/
  F : ℝ → ℝ

/-- The AQUAL action density of a MOND field theory: the free function `F` evaluated at
`|grad φ|^2 / a0^2`. -/
noncomputable def MondFieldTheory.actionDensity (T : MondFieldTheory) (rho phi : ℝ)
    (gradPhi : Fin 3 → ℝ) : ℝ :=
  aqualActionDensity T.a0 T.G T.F rho phi gradPhi

/-- The AQUAL field equation of a MOND field theory: `div (μ grad φ) = 4 π G ρ`, with the
divergence supplied. The interpolating function and the acceleration scale are data of the
theory, but the divergence is an input here. -/
noncomputable def MondFieldTheory.fieldResidual (T : MondFieldTheory) (rho divMuGrad : ℝ) :
    ℝ :=
  aqualFieldResidual T.G rho divMuGrad

end GeneralRelativity.Modified
