/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.RicciCurv
import Mathlib.Tactic.Ring

/-!

# Einstein tensor of the static spheroidal metric

The trace reversal `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of the Ricci tensor of
`g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + A² dη² + B² dφ²`, with `A² = a²(sinh²ξ + sin²η)` and
`B² = a² sinh²ξ sin²η`.

## i. Overview

The metric is diagonal, so the trace reversal changes only the four diagonal components: the
correction `-(1/2) R g_{σν}` vanishes wherever `g_{σν}` does. The off-diagonal part of the
Einstein tensor is therefore exactly that of the Ricci tensor, and the chart keeps the single
nonvanishing pair `G_{ξη} = Ric_{ξη}` of `Spheroidal/RicciCurv.lean`.

Each diagonal component is the difference of the corresponding Ricci component and half the
scalar curvature weighted by the metric component. The values below are stated in the same normal
form as the Ricci components, in the profile `f`, its first two derivatives, `a`, the two scales
`A² = S.scale` and `B² = S.axialScale`, and `sinh ξ`, `cosh ξ`, `sin η`, `cos η`: the trace
reversal is evaluated by rewriting the Ricci component, the scalar and the metric component, and
normalizing once.

## ii. Key results

- `SpheroidalMetric.einstein_tt`, `einstein_xixi`, `einstein_etaeta`, `einstein_phiphi` : the
  four diagonal components.
- `SpheroidalMetric.einstein_xieta`, `einstein_etaxi` : the two nonvanishing off-diagonal
  components, equal to the Ricci components because `g_{ξη}` vanishes.
- `SpheroidalMetric.einsteinComp_eq_zero_of_ne` : every other off-diagonal component vanishes.

## iii. Table of contents

- A. The diagonal components
- B. The off-diagonal components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-!

## A. The diagonal components

-/

/-- The time-time component of the Einstein tensor. -/
lemma einstein_tt (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inl 0) (Sum.inl 0) =
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (S.scale x)⁻¹ *
      (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) + _root_.deriv S.metricFn (radialCoord x) *
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * (-3 / 4) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) ^ 2 *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (1 / 4) + S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      (S.scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      Real.cos (polarAngle x) ^ 2 + S.metricFn (radialCoord x) * S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 4 * (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 + S.metricFn (radialCoord x) *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * (-1 / 2) + S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * (-1 / 2) + S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) -
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ + S.metricFn (radialCoord x) ^ 2 * S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 +
      S.metricFn (radialCoord x) ^ 2 * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 +
      S.metricFn (radialCoord x) ^ 2 * (S.metricFn (radialCoord x))⁻¹ *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (-1 / 4) +
      S.metricFn (radialCoord x) ^ 3 * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (-1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_tt S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_tt]
  ring_nf

/-- The radial component of the Einstein tensor. -/
lemma einstein_xixi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 0) =
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) +
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) *
      S.metricFn (radialCoord x) ^ 2 * (S.metricFn (radialCoord x))⁻¹ ^ 3 * (1 / 4) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ - S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 - S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) *
      Real.sinh (radialCoord x) * (S.scale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn (radialCoord x) *
      S.a ^ 2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 3 *
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * (-1 / 4) +
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) +
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (1 / 2) +
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) + (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (1 / 2) -
      (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      (S.scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      Real.cos (polarAngle x) ^ 2 - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 4 * (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 +
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn (radialCoord x) ^ 2 *
      (1 / 4) - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 -
      S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.scale x * (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 +
      S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_xixi S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_rr]
  ring_nf

/-- The angular component in the `η` direction of the Einstein tensor. -/
lemma einstein_etaeta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 1) =
      -(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x)) + _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * S.metricFn (radialCoord x) *
      S.scale x * (S.scale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * S.metricFn (radialCoord x) * S.scale x *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ *
      (1 / 2) + _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * S.scale x * (S.scale x)⁻¹ *
      (1 / 2) + _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * S.scale x *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.scale x *
      (S.metricFn (radialCoord x))⁻¹ * (1 / 4) - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ * (1 / 2) + S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x ^ 2 *
      (S.scale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.scale x * (S.scale x)⁻¹ * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 *
      Real.cos (polarAngle x) ^ 2 * (1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.scale x ^ 2 * (S.scale x)⁻¹ ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      (-1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x ^ 2 *
      (S.scale x)⁻¹ ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 * (1 / 2) +
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 - S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) + S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      (S.scale x)⁻¹ * (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * Real.sin (polarAngle x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x ^ 2 *
      (S.scale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * S.scale x *
      (S.scale x)⁻¹ * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ - S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ ^ 2 - S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * Real.sin (polarAngle x) ^ 4 *
      (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ - S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ -
      S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 +
      S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 -
      S.a ^ 4 * Real.sinh (radialCoord x) ^ 4 * S.scale x * (S.scale x)⁻¹ *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 +
      S.a ^ 4 * Real.sinh (radialCoord x) ^ 4 * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 + S.metricFn (radialCoord x) *
      S.scale x * (S.metricFn (radialCoord x))⁻¹ *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) +
      S.metricFn (radialCoord x) ^ 2 * S.scale x * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_etaeta S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_thetatheta]
  ring_nf

/-- The angular component in the `φ` direction of the Einstein tensor. -/
lemma einstein_phiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 2) (Sum.inr 2) =
      -(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) *
      S.axialScale x * (S.axialScale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 * S.axialScale x *
      (S.axialScale x)⁻¹ * (1 / 2) + _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * S.metricFn (radialCoord x) *
      (S.scale x)⁻¹ * S.axialScale x * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * (S.scale x)⁻¹ * S.axialScale x * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      S.axialScale x * (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.axialScale x *
      (S.metricFn (radialCoord x))⁻¹ * (1 / 4) - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) + S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.metricFn (radialCoord x) * S.axialScale x * (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.metricFn (radialCoord x) * S.axialScale x ^ 2 * (S.axialScale x)⁻¹ ^ 2 * (1 / 2) +
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 * S.axialScale x *
      (S.axialScale x)⁻¹ * (-1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ * S.axialScale x ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * (-1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ ^ 2 * S.axialScale x * (1 /
      2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      (S.scale x)⁻¹ * S.axialScale x * (1 / 2) + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.scale x * (S.scale x)⁻¹ ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ *
      Real.cos (polarAngle x) ^ 2 * (1 / 2) - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      S.scale x * (S.scale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 + S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * S.axialScale x ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 * (1 / 2) - S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.metricFn (radialCoord x) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) * S.axialScale x *
      (S.axialScale x)⁻¹ * (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.metricFn (radialCoord x) * S.axialScale x ^ 2 *
      (S.axialScale x)⁻¹ ^ 2 * (1 / 2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹ ^ 2 * S.axialScale x * (1 /
      2) + S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      (S.scale x)⁻¹ * S.axialScale x * (1 / 2) - S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.metricFn (radialCoord x) * (S.scale x)⁻¹ + S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      S.metricFn (radialCoord x) * (S.scale x)⁻¹ * S.axialScale x * (S.axialScale x)⁻¹ -
      S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 4 * S.metricFn (radialCoord x) * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 *
      S.metricFn (radialCoord x) * (S.axialScale x)⁻¹ - S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      S.metricFn (radialCoord x) * (S.scale x)⁻¹ ^ 2 * S.axialScale x - S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 + S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 *
      Real.cos (polarAngle x) ^ 2 - S.a ^ 4 * Real.sinh (radialCoord x) ^ 4 *
      Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * Real.cos (polarAngle x) ^ 2 + S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 4 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ *
      (S.axialScale x)⁻¹ * Real.cos (polarAngle x) ^ 2 + S.metricFn (radialCoord x) *
      S.axialScale x * (S.metricFn (radialCoord x))⁻¹ *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) +
      S.metricFn (radialCoord x) ^ 2 * S.axialScale x * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_phiphi S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_phiphi]
  ring_nf

/-!

## B. The off-diagonal components

-/

/-- The component `G_{ξη}` of the Einstein tensor. The metric component
`g_{ξη}` vanishes, so this is the Ricci component itself. -/
lemma einstein_xieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 1) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
      Real.sin (polarAngle x) * Real.cos (polarAngle x) * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * 2) + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
      (S.axialScale x)⁻¹ * (S.scale x)⁻¹ + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) *
      (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_xieta S x hx hcont hd hf hf',
    toCoordinateMetric_gComp,
    gComp_off S x (μ := Sum.inr 0) (ν := Sum.inr 1) (by simp)]
  ring

/-- The component `G_{ηξ}`, the mirror of `einstein_xieta`. -/
lemma einstein_etaxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
      Real.sin (polarAngle x) * Real.cos (polarAngle x) * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * 2) + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
      (S.scale x)⁻¹ * (S.axialScale x)⁻¹ + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) *
      (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_etaxi S x hx hcont hd hf,
    toCoordinateMetric_gComp,
    gComp_off S x (μ := Sum.inr 1) (ν := Sum.inr 0) (by simp)]
  ring

/-- Every off-diagonal Einstein component vanishes, except for the pair `(ξ, η)` and its
mirror. -/
lemma einsteinComp_eq_zero_of_ne (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hξη : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hηξ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.einsteinComp x σ ν = 0 := by
  rw [CoordinateMetric.einsteinComp_def,
    ricciComp_eq_zero_of_ne S x hx hcont hd hf hf' hσν hξη hηξ,
    toCoordinateMetric_gComp, gComp_off S x hσν]
  ring

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
