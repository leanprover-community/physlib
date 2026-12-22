/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.BoyerLindquist.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Doran radial functions and regular chart

The Doran axial radius, free-fall velocity `β` and regular chart for the Kerr–Newman
metric, built on the shared Boyer–Lindquist radial functions.

## i. Overview

Doran coordinates use the same Boyer–Lindquist radial coordinate `r` and polar angle `θ`,
with `Σ = r² + a² cos²θ` and `μ = 2 M r - Q²` from
`Metrics/BoyerLindquist/Basic.lean`. This file adds the axial radius `R² = r² + a²`, the
free-fall velocity `β = √μ / R` and the regular chart `r > 0`, `μ > 0`, `sin θ ≠ 0`. The
metric components themselves are in `Metrics/Doran/KerrNewman.lean`.

## ii. Key results

- `Metrics.Doran.axialRadiusSq`, `axialRadiusSq_eq` : the axial radius squared `R² = r² + a²`.
- `Metrics.Doran.radiusRoot` : its positive square root `R`.
- `Metrics.Doran.beta` : the Doran free-fall velocity `β = √μ / R`.
- `Metrics.Doran.regular` : the regular Doran chart `r > 0`, `μ > 0`, `sin θ ≠ 0` and `R² > 0`.
- `Metrics.Doran.axialRadiusSq_pos`, `Metrics.Doran.kerrNewmanSigma_pos`,
  `Metrics.Doran.radiusRoot_ne_zero` : positivity and nonvanishing facts on the regular chart.

## iii. Table of contents

- A. The axial radius and free-fall velocity
- B. Positivity and the regular chart

## iv. References

* C. Doran, *New form of the Kerr solution* (2000), Phys. Rev. D 61, 067503, Sec. 2
  (https://arxiv.org/pdf/gr-qc/9910099#page=2). [ref: doran_2000_kerr]
* T. Adamo and E. T. Newman, *The Kerr–Newman metric: A Review* (2014), Sec. 3,
  Kerr–Schild coordinates (https://arxiv.org/pdf/1410.6626#page=16).
  [ref: adamo_newman_2014_kerr_newman]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Doran

open SpaceTime
open Metrics.BoyerLindquist

/-!

## A. The axial radius and free-fall velocity

The Doran chart keeps the Boyer–Lindquist radius and polar angle and adds the axial
radius squared `R² = r² + a²` and the free-fall velocity `β = √μ / R`.

-/

/-- The axial radius squared `R² = r² + a²`. -/
noncomputable def axialRadiusSq (a : ℝ) (x : SpaceTime 3) : ℝ :=
  radius x ^ 2 + a ^ 2

/-- The defining formula for `R²`. -/
lemma axialRadiusSq_eq (a : ℝ) (x : SpaceTime 3) :
    axialRadiusSq a x = radius x ^ 2 + a ^ 2 := rfl

/-- The positive square root of the axial radius squared, `R = √(r² + a²)`. -/
noncomputable def radiusRoot (a : ℝ) (x : SpaceTime 3) : ℝ :=
  Real.sqrt (axialRadiusSq a x)

/-- The Doran free-fall velocity `β = √μ / R`. -/
noncomputable def beta (M Q a : ℝ) (x : SpaceTime 3) : ℝ :=
  Real.sqrt (kerrNewmanMu M Q x) / radiusRoot a x

/-!

## B. Positivity and the regular chart

The regular Doran chart keeps `r > 0`, `μ > 0` and `sin θ ≠ 0`, where the axial radius,
`Σ`, `μ` and the square root `R` are nonzero.

-/

/-- The regular Doran chart: `r > 0`, `μ > 0`, `sin θ ≠ 0` and `R² > 0`. -/
def regular (M Q a : ℝ) : Set (SpaceTime 3) :=
  {x | 0 < radius x ∧ 0 < kerrNewmanMu M Q x ∧ Real.sin (polar x) ≠ 0 ∧
    0 < axialRadiusSq a x}

/-- The axial radius squared is positive when `r > 0`. -/
lemma axialRadiusSq_pos (a : ℝ) (x : SpaceTime 3) (hr : 0 < radius x) :
    0 < axialRadiusSq a x := by
  rw [axialRadiusSq_eq]
  nlinarith [pow_pos hr 2, sq_nonneg a]

/-- The Boyer–Lindquist function `Σ` is positive when `r > 0`. -/
lemma kerrNewmanSigma_pos (a : ℝ) (x : SpaceTime 3) (hr : 0 < radius x) :
    0 < kerrNewmanSigma a x := by
  rw [kerrNewmanSigma_eq]
  have hr' : 0 < x (Sum.inr 0) := by rwa [radius_eq] at hr
  nlinarith [pow_pos hr' 2, sq_nonneg a, sq_nonneg (Real.cos (x (Sum.inr 1)))]

/-- The square root `R` is nonzero when `r > 0`. -/
lemma radiusRoot_ne_zero (a : ℝ) (x : SpaceTime 3) (hr : 0 < radius x) :
    radiusRoot a x ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (axialRadiusSq_pos a x hr))

end Metrics.Doran

end GeneralRelativity
