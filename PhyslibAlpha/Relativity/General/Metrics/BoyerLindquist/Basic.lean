/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
import Mathlib.Tactic.Ring

/-!

# Boyer–Lindquist Kerr–Newman functions

The coordinate slots and radial functions `Σ`, `μ`, `Δ` and `A` of the Boyer–Lindquist
Kerr–Newman chart, with their defining formulas and determinant identity.

## i. Overview

The Boyer–Lindquist functions collect the radial, polar, mass, charge and spin dependence
of the Kerr–Newman metric. They are shared by the Kerr–Newman chart and by the comparison
charts that refer to the same Boyer–Lindquist coordinates. The coordinate order is
`x = (t, r, θ, φ)`, so the time slot is `Sum.inl 0` and the spatial slots `Sum.inr 0`,
`Sum.inr 1` and `Sum.inr 2` are `r`, `θ` and `φ`.

## ii. Key results

- `radius`, `polar` : the Boyer–Lindquist radial coordinate `r` and polar angle `θ`.
- `kerrNewmanSigma`, `kerrNewmanMu`, `kerrNewmanDelta`, `kerrNewmanAxialFactor` : the
  Boyer–Lindquist functions `Σ`, `μ`, `Δ` and `A`.
- `kerrNewmanSigma_eq`, `kerrNewmanMu_eq`, `kerrNewmanDelta_eq`, `kerrNewmanAxialFactor_eq` :
  their defining formulas.
- `kerrNewmanAxialFactor_eq_sigma` : the identity `A = Σ (r² + a²) + μ a² sin²θ`.
- `tphi_det_id` : the `(t, φ)` block determinant identity
  `(Σ - μ) A + μ² a² sin²θ = Σ² Δ`.

## iii. Table of contents

- A. Coordinate slots and radial functions
- B. Identities among the radial functions

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3).
  [ref: wald_1984_general_relativity]
* T. Adamo and E. T. Newman, *The Kerr–Newman metric: A Review* (2014), Sec. 3,
  Kerr–Schild coordinates (https://arxiv.org/pdf/1410.6626#page=16).
  [ref: adamo_newman_2014_kerr_newman]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime
open scoped SpaceTime

namespace Metrics.BoyerLindquist

/-!

## A. Coordinate slots and radial functions

The radial and polar coordinate functions `Σ`, `μ`, `Δ` and `A` collect the mass, charge and spin
dependence of the Boyer–Lindquist Kerr–Newman metric.

-/

/-- The Boyer–Lindquist radial coordinate `r`. -/
noncomputable def radius (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The defining formula for `r`. -/
lemma radius_eq (x : SpaceTime 3) : radius x = x (Sum.inr 0) := rfl

/-- The polar angle `θ`. -/
noncomputable def polar (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The defining formula for `θ`. -/
lemma polar_eq (x : SpaceTime 3) : polar x = x (Sum.inr 1) := rfl

/-- The Boyer–Lindquist function `Σ = r² + a² cos²θ`. -/
noncomputable def kerrNewmanSigma (a : ℝ) (x : SpaceTime 3) : ℝ :=
  x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2

/-- The defining formula for `Σ`. -/
lemma kerrNewmanSigma_eq (a : ℝ) (x : SpaceTime 3) :
    kerrNewmanSigma a x = x (Sum.inr 0) ^ 2 + a ^ 2 * Real.cos (x (Sum.inr 1)) ^ 2 := rfl

/-- The Boyer–Lindquist function `μ = 2 M r - Q²`. -/
noncomputable def kerrNewmanMu (M Q : ℝ) (x : SpaceTime 3) : ℝ :=
  2 * M * x (Sum.inr 0) - Q ^ 2

/-- The defining formula for `μ`. -/
lemma kerrNewmanMu_eq (M Q : ℝ) (x : SpaceTime 3) :
    kerrNewmanMu M Q x = 2 * M * x (Sum.inr 0) - Q ^ 2 := rfl

/-- The Boyer–Lindquist horizon function `Δ = r² - 2 M r + a² + Q²`. -/
noncomputable def kerrNewmanDelta (M Q a : ℝ) (x : SpaceTime 3) : ℝ :=
  x (Sum.inr 0) ^ 2 - 2 * M * x (Sum.inr 0) + a ^ 2 + Q ^ 2

/-- The defining formula for `Δ`. -/
lemma kerrNewmanDelta_eq (M Q a : ℝ) (x : SpaceTime 3) :
    kerrNewmanDelta M Q a x =
      x (Sum.inr 0) ^ 2 - 2 * M * x (Sum.inr 0) + a ^ 2 + Q ^ 2 := rfl

/-- The Boyer–Lindquist function `A = (r² + a²)² - a² Δ sin²θ`. -/
noncomputable def kerrNewmanAxialFactor (M Q a : ℝ) (x : SpaceTime 3) : ℝ :=
  (x (Sum.inr 0) ^ 2 + a ^ 2) ^ 2 -
    a ^ 2 * kerrNewmanDelta M Q a x * Real.sin (x (Sum.inr 1)) ^ 2

/-- The defining formula for `A`. -/
lemma kerrNewmanAxialFactor_eq (M Q a : ℝ) (x : SpaceTime 3) :
    kerrNewmanAxialFactor M Q a x =
      (x (Sum.inr 0) ^ 2 + a ^ 2) ^ 2 -
        a ^ 2 * kerrNewmanDelta M Q a x * Real.sin (x (Sum.inr 1)) ^ 2 := rfl

/-!

## B. Identities among the radial functions

The determinant of the `(t, φ)` block is the main identity needed for the inverse metric.

-/

/-- The Boyer–Lindquist identity `A = Σ (r² + a²) + μ a² sin²θ`. -/
lemma kerrNewmanAxialFactor_eq_sigma (M Q a : ℝ) (x : SpaceTime 3) :
    kerrNewmanAxialFactor M Q a x =
      kerrNewmanSigma a x * (x (Sum.inr 0) ^ 2 + a ^ 2)
        + kerrNewmanMu M Q x * a ^ 2 * Real.sin (x (Sum.inr 1)) ^ 2 := by
  simp only [kerrNewmanAxialFactor_eq, kerrNewmanSigma_eq, kerrNewmanMu_eq,
    kerrNewmanDelta_eq]
  rw [Real.sin_sq (x (Sum.inr 1))]
  ring

/-- The determinant identity of the `(t, φ)` metric block:
`(Σ - μ) A + μ² a² sin²θ = Σ² Δ`. -/
lemma tphi_det_id (M Q a : ℝ) (x : SpaceTime 3) :
    (kerrNewmanSigma a x - kerrNewmanMu M Q x) * kerrNewmanAxialFactor M Q a x
      + kerrNewmanMu M Q x ^ 2 * a ^ 2 * Real.sin (x (Sum.inr 1)) ^ 2
      = kerrNewmanSigma a x ^ 2 * kerrNewmanDelta M Q a x := by
  simp only [kerrNewmanSigma_eq, kerrNewmanMu_eq, kerrNewmanDelta_eq,
    kerrNewmanAxialFactor_eq]
  rw [Real.sin_sq (x (Sum.inr 1))]
  ring

end Metrics.BoyerLindquist

end GeneralRelativity
