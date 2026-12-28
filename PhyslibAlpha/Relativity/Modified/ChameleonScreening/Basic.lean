/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!

# Chameleon mass, range, and Yukawa suppression

Density-dependent scalar mass, Compton range contraction, and Yukawa suppression of fifth forces.

## i. Overview

Scalar–tensor and `f(R)` models evade solar-system bounds through chameleon screening. In a dense
environment the effective scalar mass grows with the ambient matter density, which shrinks the
Compton wavelength and suppresses the fifth force beyond that range.

This module defines `ChameleonModel` and the environment-dependent mass, Compton range, and Yukawa
suppression factor of the scalar field.

## ii. Key results

- `ChameleonModel`, `ChameleonModel.massSq`, `ChameleonModel.mass` : chameleon scalar model
  parameterized by a non-negative density–mass coupling `c`.
- `comptonRange`, `ChameleonModel.range`, `ChameleonModel.suppression` : Compton range and Yukawa
  suppression of the scalar field.
- `ChameleonModel.mass_mono`, `ChameleonModel.range_shrinks`, `yukawaSuppression_lt_half` :
  monotonicity of the mass and Compton range, and suppression beyond one Compton range.

## iii. Table of contents

- A. Environment-dependent mass, range, and Yukawa suppression

## iv. References

* Justin Khoury and Amanda Weltman, *Chameleon Fields: Awaiting Surprises for Tests of Gravity in
  Space*, *Physical Review Letters* (2004), pp. 1-4 (https://arxiv.org/pdf/astro-ph/0309300#page=1).
  [ref: KhouryWeltman2004]
* Justin Khoury and Amanda Weltman, *Chameleon Cosmology*, *Physical Review D* (2004), Sec. II-IV
  (https://arxiv.org/pdf/astro-ph/0309411#page=2). [ref: KhouryWeltman2004Cosmology]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace ChameleonScreening

/-!

## A. Environment-dependent mass, range, and Yukawa suppression

In dense ambient matter, `ChameleonModel.mass` grows with the density, contracting `comptonRange`
and exponentially damping fifth forces via `yukawaSuppression`.

-/

/-- Chameleon scalar screening model whose squared mass is the ambient density times a
non-negative coupling `c`. -/
structure ChameleonModel where
  /-- Ambient density-to-mass-squared coupling constant `c`. -/
  c : ℝ
  /-- The coupling is non-negative, so denser matter increases the scalar mass. -/
  nonneg : 0 ≤ c

/-- Squared chameleon mass at ambient matter density `ρ`. -/
def ChameleonModel.massSq (M : ChameleonModel) (ρ : ℝ) : ℝ := ρ * M.c

/-- Chameleon scalar mass at ambient matter density `ρ`. -/
noncomputable def ChameleonModel.mass (M : ChameleonModel) (ρ : ℝ) : ℝ :=
  Real.sqrt (M.massSq ρ)

/-- A denser environment produces a heavier chameleon scalar. -/
lemma ChameleonModel.mass_mono (M : ChameleonModel) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    M.mass ρ₁ ≤ M.mass ρ₂ :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h M.nonneg)

/-- Compton wavelength `λ = 1 / m` of a scalar of mass `m`. -/
noncomputable def comptonRange (m : ℝ) : ℝ := 1 / m

/-- Compton wavelength of the chameleon scalar in ambient matter density `ρ`. -/
noncomputable def ChameleonModel.range (M : ChameleonModel) (ρ : ℝ) : ℝ :=
  ChameleonScreening.comptonRange (M.mass ρ)

/-- A heavier scalar has a shorter Compton range. -/
lemma comptonRange_antitone {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h : m₁ ≤ m₂) :
    comptonRange m₂ ≤ comptonRange m₁ :=
  one_div_le_one_div_of_le h₁ h

/-- In a denser environment, the chameleon Compton range shrinks. -/
lemma ChameleonModel.range_shrinks (M : ChameleonModel) {ρ₁ ρ₂ : ℝ} (hpos : 0 < M.mass ρ₁)
    (h : ρ₁ ≤ ρ₂) :
    ChameleonScreening.comptonRange (M.mass ρ₂) ≤
    ChameleonScreening.comptonRange (M.mass ρ₁) :=
  ChameleonScreening.comptonRange_antitone hpos (M.mass_mono h)

/-- Yukawa suppression factor `e^{-x}` at dimensionless distance `x = r / λ`. -/
noncomputable def yukawaSuppression (x : ℝ) : ℝ := Real.exp (-x)

/-- Yukawa suppression at radius `r` for a chameleon in ambient matter density `ρ`. -/
noncomputable def ChameleonModel.suppression (M : ChameleonModel) (ρ r : ℝ) : ℝ :=
  ChameleonScreening.yukawaSuppression (r / M.range ρ)

/-- Beyond one Compton range (`r ≥ λ`), the Yukawa factor drops below `1/2`. -/
lemma yukawaSuppression_lt_half {x : ℝ} (h : 1 ≤ x) : yukawaSuppression x < 1 / 2 := by
  have h1 : yukawaSuppression x ≤ Real.exp (-1) := by
    simp only [yukawaSuppression]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhalf : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.exp_one_gt_d9])
  linarith

end ChameleonScreening

end GeneralRelativity.Modified
