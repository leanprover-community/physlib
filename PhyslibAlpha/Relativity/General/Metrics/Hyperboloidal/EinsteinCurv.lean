/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Metrics.Hyperboloidal.RicciCurv
import Mathlib.Tactic.Ring

/-!

# Einstein tensor of the static hyperboloidal metric

The trace reversal `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of the Ricci tensor of
`g = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν² + a² cosh²μ sin²ν dφ²`.

## i. Overview

The metric is diagonal, so the trace reversal changes only the four diagonal components: the
correction `-(1/2) R g_{σν}` vanishes wherever `g_{σν}` does. The off-diagonal part of the Einstein
tensor is therefore exactly that of the Ricci tensor, and the chart keeps the pair `G_{μν}` and its
mirror `G_{νμ}`, produced by the hyperbolic scale `a²(cosh²μ - sin²ν)` that couples the two
hyperboloidal coordinates.

Each diagonal component is the difference of the corresponding Ricci component and half the scalar
curvature weighted by the metric component. The metric components are `-f`, `f⁻¹`, `A` and `B`, with
`A = a²(cosh²μ - sin²ν)` and `B = a² cosh²μ sin²ν`, so the values below are sums of terms in `f`,
`f'`, `f''`, the hyperbolic functions of `μ`, the trigonometric functions of `ν`, and the inverse
scales `A⁻¹` and `B⁻¹`.

## ii. Key results

- `HyperboloidalMetric.einstein_tt`, `einstein_mumu`, `einstein_nunu`, `einstein_phiphi` : the four
  diagonal components.
- `HyperboloidalMetric.einstein_munu`, `einstein_numu` : the two nonvanishing off-diagonal
  components.
- `HyperboloidalMetric.einsteinComp_eq_zero_of_ne` : every other off-diagonal component
  vanishes.

## iii. Table of contents

- A. The diagonal components
- B. The off-diagonal components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Hyperboloidal

namespace HyperboloidalMetric

/-!

## A. The diagonal components

-/

/-- The time-time component of the Einstein tensor. -/
lemma einstein_tt (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inl 0) (Sum.inl 0) =
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 *
      Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * (S.scale x)⁻¹ * (S.metricFn
      (radialCoord x))⁻¹ * (-1 / 2) + _root_.deriv S.metricFn (radialCoord x) * S.metricFn
      (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)
      * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ *
      (-1 / 2) + _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * (S.metricFn
      (radialCoord x))⁻¹ * (-3 / 4) + _root_.deriv S.metricFn (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) ^ 2 * (S.metricFn (radialCoord x))⁻¹ ^ 2 * (1 / 4) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹
      * Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹
      * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (-1 / 2) -
      S.metricFn (radialCoord x) * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹
      ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2
      + S.metricFn (radialCoord x) * S.a ^ 4 * Real.cosh (radialCoord x) ^ 4 * (S.scale
      x)⁻¹ * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x)
      ^ 2 + S.metricFn (radialCoord x) * _root_.deriv (_root_.deriv S.metricFn)
      (radialCoord x) * (1 / 2) + S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * (-1 / 2) + S.metricFn
      (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (-1 /
      2) + S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) ^ 2 *
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale
      x)⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord
      x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (-1
      / 2) + S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) - S.metricFn (radialCoord
      x) ^ 2 * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ + S.metricFn
      (radialCoord x) ^ 2 * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 + S.metricFn (radialCoord x) ^ 2 * S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle
      x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 + S.metricFn (radialCoord x) ^ 2 * (S.metricFn
      (radialCoord x))⁻¹ * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (-1 /
      4) + S.metricFn (radialCoord x) ^ 3 * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (-1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_tt S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_tt]
  ring_nf

/-- The radial component of the Einstein tensor. -/
lemma einstein_mumu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 0) =
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + _root_.deriv (_root_.deriv
      S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) ^ 2 * (S.metricFn
      (radialCoord x))⁻¹ ^ 3 * (1 / 4) + S.metricFn (radialCoord x) * (S.metricFn
      (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale
      x)⁻¹ ^ 2 * (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
      S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (1 / 2) + S.metricFn
      (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord
      x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 /
      2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1
      / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * (1 / 2) + S.metricFn
      (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord
      x) ^ 2 * (S.scale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn
      (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle
      x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) + S.metricFn (radialCoord
      x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord
      x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ - S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
      S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale
      x)⁻¹ ^ 2 - S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle
      x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 + S.metricFn (radialCoord x) * (S.metricFn
      (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * (S.scale x)⁻¹ * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 * _root_.deriv
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh
      (radialCoord x) * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 3 * _root_.deriv
      S.metricFn (radialCoord x) ^ 2 * (-1 / 4) + (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2
      * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) + (S.metricFn (radialCoord x))⁻¹ *
      S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 *
      (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (1 / 2) + (S.metricFn (radialCoord
      x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * Real.sin
      (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) + (S.metricFn
      (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (1 / 2) +
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * (S.scale
      x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x)
      ^ 2 - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 * Real.cosh (radialCoord x) ^ 4 *
      (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 * Real.cos
      (polarAngle x) ^ 2 + (S.metricFn (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn
      (radialCoord x) ^ 2 * (1 / 4) - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
      ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^
      2 * S.scale x * (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 +
      S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_mumu S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_rr]
  ring_nf

/-- The angular component at `ν` of the Einstein tensor. -/
lemma einstein_nunu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 1) =
      -(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) *
      Real.sinh (radialCoord x)) + _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * S.metricFn (radialCoord x) *
      S.scale x * (S.scale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh
      (radialCoord x) * S.metricFn (radialCoord x) * S.scale x * Real.sin (polarAngle x) ^
      2 * (S.axialScale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh
      (radialCoord x) * S.scale x * (S.scale x)⁻¹ * (1 / 2) + _root_.deriv S.metricFn
      (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
      S.scale x * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * (S.metricFn
      (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + _root_.deriv S.metricFn (radialCoord x) ^ 2 *
      S.scale x * (S.metricFn (radialCoord x))⁻¹ * (1 / 4) - S.a ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) + S.a ^ 2 * Real.cosh (radialCoord
      x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ * (1 / 2) + S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * Real.sin
      (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * Real.sin
      (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord
      x) ^ 2 * S.metricFn (radialCoord x) * S.scale x ^ 2 * (S.scale x)⁻¹ ^ 2 * (1 / 2) +
      S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ * Real.sin
      (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) + S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (1 / 2) + S.a ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * S.scale x ^ 2 * (S.scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2
      * (S.axialScale x)⁻¹ * (-1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x
      ^ 2 * (S.scale x)⁻¹ ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (1 / 2)
      + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 - S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) + S.a ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ * (1 /
      2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x
      * Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x ^ 2 * (S.scale x)⁻¹ ^ 2
      * (1 / 2) + S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2
      * (S.axialScale x)⁻¹ - S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ ^ 2 -
      S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn
      (radialCoord x) * S.scale x * Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 +
      S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn
      (radialCoord x) * (S.scale x)⁻¹ - S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ + S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale
      x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x)
      ^ 2 - S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * Real.sin (polarAngle
      x) ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 - S.a ^ 4 * Real.cosh
      (radialCoord x) ^ 4 * S.scale x * (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 + S.a ^ 4 * Real.cosh
      (radialCoord x) ^ 4 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 * Real.cos
      (polarAngle x) ^ 2 + S.metricFn (radialCoord x) * S.scale x * (S.metricFn
      (radialCoord x))⁻¹ * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4)
      + S.metricFn (radialCoord x) ^ 2 * S.scale x * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_nunu S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_thetatheta]
  ring_nf

/-- The azimuthal component of the Einstein tensor. -/
lemma einstein_phiphi (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 2) (Sum.inr 2) =
      -(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) *
      Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2) + _root_.deriv S.metricFn
      (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
      Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) * S.axialScale x *
      (S.axialScale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh
      (radialCoord x) * Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ *
      (1 / 2) + _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord
      x) * Real.sinh (radialCoord x) * S.metricFn (radialCoord x) * (S.scale x)⁻¹ *
      S.axialScale x * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) + _root_.deriv S.metricFn
      (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
      (S.scale x)⁻¹ * S.axialScale x * (1 / 2) + _root_.deriv S.metricFn (radialCoord x) ^
      2 * S.metricFn (radialCoord x) * S.axialScale x * (S.metricFn (radialCoord x))⁻¹ ^ 2
      * (-1 / 4) + _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.axialScale x *
      (S.metricFn (radialCoord x))⁻¹ * (1 / 4) - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) + S.a ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) *
      S.axialScale x * (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^
      2 * Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) * S.axialScale x ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 + S.a ^ 2 * Real.cosh (radialCoord
      x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * S.axialScale x
      * (S.axialScale x)⁻¹ * (-1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 2 * (S.scale x)⁻¹ * S.axialScale x ^ 2 * (S.axialScale x)⁻¹ ^ 2 *
      (-1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      S.scale x * (S.scale x)⁻¹ ^ 2 * S.axialScale x * (1 / 2) + S.a ^ 2 * Real.cosh
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ * S.axialScale x *
      (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (1 / 2) - S.a ^ 2
      * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * Real.cos
      (polarAngle x) ^ 2 + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ *
      S.axialScale x ^ 2 * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (1 / 2) -
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.metricFn
      (radialCoord x) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^
      2 * S.metricFn (radialCoord x) * S.axialScale x * (S.axialScale x)⁻¹ * (1 / 2) + S.a
      ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.metricFn
      (radialCoord x) * S.axialScale x ^ 2 * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x * (S.scale
      x)⁻¹ ^ 2 * S.axialScale x * (1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * (S.scale x)⁻¹ * S.axialScale x * (1 / 2) - S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle
      x) ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ + S.a ^ 4 * Real.cosh
      (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.metricFn (radialCoord x) * (S.scale x)⁻¹ * S.axialScale x * (S.axialScale x)⁻¹ -
      S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin
      (polarAngle x) ^ 4 * S.metricFn (radialCoord x) * S.axialScale x * (S.axialScale x)⁻¹
      ^ 2 + S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 4 * S.metricFn (radialCoord x) * (S.axialScale x)⁻¹ - S.a ^
      4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn
      (radialCoord x) * (S.scale x)⁻¹ ^ 2 * S.axialScale x + S.a ^ 4 * Real.cosh
      (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 * S.axialScale
      x * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 - S.a ^ 4 * Real.cosh
      (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 * Real.cos
      (polarAngle x) ^ 2 - S.a ^ 4 * Real.cosh (radialCoord x) ^ 4 * Real.sin (polarAngle
      x) ^ 2 * (S.scale x)⁻¹ * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * Real.cos
      (polarAngle x) ^ 2 + S.a ^ 4 * Real.cosh (radialCoord x) ^ 4 * Real.sin (polarAngle
      x) ^ 2 * (S.scale x)⁻¹ * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 +
      S.metricFn (radialCoord x) * S.axialScale x * (S.metricFn (radialCoord x))⁻¹ *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) + S.metricFn
      (radialCoord x) ^ 2 * S.axialScale x * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_phiphi S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_phiphi]
  ring_nf

/-!

## B. The off-diagonal components

-/

/-- The `(μ, ν)` component of the Einstein tensor, which is the Ricci component itself because
`g_{μν}` vanishes. -/
lemma einstein_munu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 1) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin
      (polarAngle x) * Real.cos (polarAngle x) * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 *
      2) + S.a ^ 4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) ^ 3 * Real.sin
      (polarAngle x) * Real.cos (polarAngle x) * (S.axialScale x)⁻¹ * (S.scale x)⁻¹ + S.a ^
      4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) ^ 3 * Real.sin (polarAngle
      x) ^ 3 * Real.cos (polarAngle x) * (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_munu S x hx hcont hd hf hf']
  simp only [toCoordinateMetric_gComp]
  simp [gComp, Sum.inr.injEq]

/-- The `(ν, μ)` component of the Einstein tensor, the mirror of `einstein_munu`. -/
lemma einstein_numu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin
      (polarAngle x) * Real.cos (polarAngle x) * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 *
      2) + S.a ^ 4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) ^ 3 * Real.sin
      (polarAngle x) * Real.cos (polarAngle x) * (S.axialScale x)⁻¹ * (S.scale x)⁻¹ + S.a ^
      4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) ^ 3 * Real.sin (polarAngle
      x) ^ 3 * Real.cos (polarAngle x) * (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_numu S x hx hcont hd hf]
  simp only [toCoordinateMetric_gComp]
  simp [gComp, Sum.inr.injEq]
  ring_nf


/-- Every off-diagonal Einstein component vanishes, except for the pair `(μ, ν)` and its mirror.
The Ricci component vanishes by `ricciComp_eq_zero_of_ne` and the metric component by the diagonal
shape of the chart. -/
lemma einsteinComp_eq_zero_of_ne (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hμν : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hνμ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.einsteinComp x σ ν = 0 := by
  rw [CoordinateMetric.einsteinComp_def,
    ricciComp_eq_zero_of_ne S x hx hcont hd hf hf' hσν hμν hνμ,
    toCoordinateMetric_gComp, gComp_off S x hσν]
  ring

end HyperboloidalMetric

end Metrics.Hyperboloidal

end GeneralRelativity
