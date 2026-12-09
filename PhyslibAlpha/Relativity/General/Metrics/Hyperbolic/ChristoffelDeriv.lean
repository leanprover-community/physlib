/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Hyperbolic.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Derivatives of the hyperboloidal Christoffel symbols

The derivatives of the static pair of Christoffel symbols along the radial coordinate, as the
curvature components require them.

## i. Overview

The Riemann components are built from `∂_μ Γ^ρ_{νσ}`. For the static pair the closed forms
`f'/(2f)`, `f f'/2` and `-f'/(2f)` depend on the radial coordinate alone, so their derivative along
`ξ` is the ordinary derivative of a one-variable function, and their derivative along `t` vanishes.

The three derivative lemmas below are stated with the eventual differentiability and nonvanishing
of `f` as hypotheses, because the closed forms are only valid where the chart is regular; that is
the same shape as the spherical chart's derivative layer.

## ii. Key results

- `HyperbolicMetric.deriv_christoffel_ttr`, `deriv_christoffel_rtt`, `deriv_christoffel_rrr` :
  `∂_ξ` of the three static symbols.
- `HyperbolicMetric.deriv_christoffel_time` : the derivative along `t` of any symbol, which
  vanishes because no closed form depends on `t`.

## iii. Table of contents

- A. The static pair along the radial coordinate
- B. The time derivative

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.4). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Hyperbolic

namespace HyperbolicMetric

/-!

## A. The static pair along the radial coordinate

-/

/-- `∂_ξ Γ^t_{tξ} = d/dξ (f'/(2f))`. -/
lemma deriv_christoffel_ttr (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (hz : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inl i) (Sum.inr 0)) x =
      (deriv (deriv S.metricFn) (radialCoord x) * (2 * S.metricFn (radialCoord x)) -
          deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn
          (radialCoord x) hf hf' hf0)
        (Sum.inr 0)
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_ttr S y i hdy hzy

/-- `∂_ξ Γ^ξ_{tt} = d/dξ (f f'/2)`. -/
lemma deriv_christoffel_rtt (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      (deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_metricFn_mul_derivFn_div_two S.metricFn
          (radialCoord x) hf hf') (Sum.inr 0)
  · filter_upwards [hd] with y hdy
    exact christoffel_rtt S y i hdy

/-- `∂_ξ Γ^ξ_{ξξ} = d/dξ (-f'/(2f))`. -/
lemma deriv_christoffel_rrr (S : HyperbolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (hz : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      (-(deriv (deriv S.metricFn) (radialCoord x)) * (2 * S.metricFn (radialCoord x)) -
          -(deriv S.metricFn (radialCoord x)) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_neg_derivFn_div_two_mul S.metricFn
          (radialCoord x) hf hf' hf0)
        (Sum.inr 0)
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_rrr S y hdy hzy

/-!

## B. The time derivative

No closed form of the hyperboloidal Christoffel symbols depends on `t`, so every symbol has a
vanishing
derivative along the time direction.

-/

/-- The derivative of a hyperboloidal Christoffel symbol along `t` vanishes. -/
lemma deriv_christoffel_time (S : HyperbolicMetric) (x : SpaceTime 3) (j : Fin 1)
    (k i m : Fin 1 ⊕ Fin 3)
    (h : ∀ᶠ y in nhds x, S.toCoordinateMetric.christoffel y k i m =
      S.toCoordinateMetric.christoffel x k i m) :
    ∂_ (Sum.inl j) (fun y => S.toCoordinateMetric.christoffel y k i m) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inl j) h, SpaceTime.deriv_const_at]

end HyperbolicMetric

end Metrics.Hyperbolic

end GeneralRelativity
