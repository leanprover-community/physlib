/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.RicciCurv
import Mathlib.Tactic.Ring

/-!

# Einstein tensor of the static paraboloidal metric

The trace reversal `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of the Ricci tensor of
`g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`.

## i. Overview

The metric is diagonal, so the trace reversal changes only the four diagonal components: the
correction `-(1/2) R g_{σν}` vanishes wherever `g_{σν}` does. The off-diagonal part of the Einstein
tensor is therefore exactly that of the Ricci tensor, and the chart keeps the pair `G_{στ}` and its
mirror `G_{τσ}`, whose common value `(τ(σ² + τ²))⁻¹ σ - (τ σ)⁻¹` is the Ricci component.

Each diagonal component is the difference of the corresponding Ricci component and half the scalar
curvature weighted by the metric component. The chart has no trigonometric factor, so the values
below are sums of terms in `f`, `f'`, `f''`, `σ`, `τ`, the scale `A² = σ² + τ²` and the axial scale
`σ²τ²`, in which the inverse metric entries appear as negative powers.

## ii. Key results

- `ParaboloidalMetric.einstein_tt`, `einstein_sigmasigma`, `einstein_tautau`,
  `einstein_phiphi` : the four diagonal components.
- `ParaboloidalMetric.einstein_sigmatau`, `einstein_tausigma` : the two nonvanishing off-diagonal
  components.
- `ParaboloidalMetric.einsteinComp_eq_zero_of_ne` : every other off-diagonal component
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

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## A. The diagonal components

-/

/-- The time-time component of the Einstein tensor. -/
lemma einstein_tt (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inl 0) (Sum.inl 0) =
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * radialCoord x
      * polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) + _root_.deriv S.metricFn
      (radialCoord x) * S.metricFn (radialCoord x) * (radialCoord x)⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) ^ 2 *
      radialCoord x * (S.scale x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) ^ 2 *
      (radialCoord x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) ^ 2 * (1 / 2) + _root_.deriv S.metricFn (radialCoord x) ^
      2 * S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * (-3 / 4) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) ^ 2 *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (1 / 4) + S.metricFn (radialCoord x) *
      radialCoord x ^ 2 * (S.scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹ * (S.axialScale
      x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) * radialCoord x ^ 4 * (S.scale x)⁻¹ ^ 2 *
      (S.axialScale x)⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) * (S.scale x)⁻¹ ^ 2 *
      polarAngle x * (polarAngle x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) * _root_.deriv
      (_root_.deriv S.metricFn) (radialCoord x) * (1 / 2) + S.metricFn (radialCoord x) ^ 2
      * radialCoord x * (S.scale x)⁻¹ * (radialCoord x)⁻¹ * (-1 / 2) + S.metricFn
      (radialCoord x) ^ 2 * radialCoord x * (radialCoord x)⁻¹ * polarAngle x ^ 2 *
      (S.axialScale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) ^ 2 * radialCoord x ^ 2 *
      (S.scale x)⁻¹ * polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) + S.metricFn
      (radialCoord x) ^ 2 * radialCoord x ^ 2 * (S.scale x)⁻¹ ^ 2 * (1 / 2) + S.metricFn
      (radialCoord x) ^ 2 * (S.scale x)⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) ^ 2 *
      (S.scale x)⁻¹ ^ 2 * polarAngle x ^ 2 * (-1 / 2) + S.metricFn (radialCoord x) ^ 2 *
      (S.metricFn (radialCoord x))⁻¹ * _root_.deriv (_root_.deriv S.metricFn) (radialCoord
      x) * (-1 / 4) + S.metricFn (radialCoord x) ^ 2 * polarAngle x ^ 2 * (S.axialScale
      x)⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) ^ 3 * (S.metricFn (radialCoord x))⁻¹ ^ 2
      * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (-1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_tt S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_tt]
  ring_nf

/-- The radial component at `σ` of the Einstein tensor. -/
lemma einstein_sigmasigma (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 0) =
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + _root_.deriv (_root_.deriv
      S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) ^ 2 * (S.metricFn
      (radialCoord x))⁻¹ ^ 3 * (1 / 4) + S.metricFn (radialCoord x) * (S.metricFn
      (radialCoord x))⁻¹ * radialCoord x * (S.scale x)⁻¹ * (radialCoord x)⁻¹ * (1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * radialCoord x *
      (radialCoord x)⁻¹ * polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) + S.metricFn
      (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * radialCoord x ^ 2 * (S.scale x)⁻¹
      * polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * radialCoord x ^ 2 * (S.scale x)⁻¹ ^ 2 * (-1 / 2) +
      S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * (S.scale x)⁻¹ * (1 / 2)
      + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * (S.scale x)⁻¹ ^ 2 *
      polarAngle x ^ 2 * (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord
      x))⁻¹ * polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x)
      * (S.metricFn (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn (radialCoord x) *
      radialCoord x * (S.scale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn
      (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn (radialCoord x) * (radialCoord x)⁻¹
      * (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 3 *
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * (-1 / 4) + (S.metricFn (radialCoord
      x))⁻¹ * _root_.deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 *
      (S.axialScale x)⁻¹ * (1 / 2) + (S.metricFn (radialCoord x))⁻¹ * _root_.deriv
      S.metricFn (radialCoord x) * (radialCoord x)⁻¹ * (-1 / 2) + (S.metricFn (radialCoord
      x))⁻¹ * radialCoord x ^ 2 * (S.scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹ *
      (S.axialScale x)⁻¹ * (-1 / 2) + (S.metricFn (radialCoord x))⁻¹ * radialCoord x ^ 4 *
      (S.scale x)⁻¹ ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + (S.metricFn (radialCoord x))⁻¹ *
      (S.scale x)⁻¹ ^ 2 * polarAngle x * (polarAngle x)⁻¹ * (-1 / 2) + (S.metricFn
      (radialCoord x))⁻¹ ^ 2 * _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 4) -
      (S.scale x)⁻¹ ^ 2 * polarAngle x ^ 2 := by
  rw [CoordinateMetric.einsteinComp_def, ricci_sigmasigma S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_sigmasigma]
  ring_nf

/-- The angular component at `τ` of the Einstein tensor. -/
lemma einstein_tautau (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 1) =
      -(_root_.deriv S.metricFn (radialCoord x) * radialCoord x) + _root_.deriv S.metricFn
      (radialCoord x) * radialCoord x * S.metricFn (radialCoord x) * S.scale x * (S.scale
      x)⁻¹ * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) + _root_.deriv S.metricFn
      (radialCoord x) * radialCoord x * S.scale x * (S.scale x)⁻¹ * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) * radialCoord x * S.scale x * polarAngle x ^ 2 *
      (S.axialScale x)⁻¹ * (1 / 2) + _root_.deriv S.metricFn (radialCoord x) * S.metricFn
      (radialCoord x) * (radialCoord x)⁻¹ * S.scale x * (S.metricFn (radialCoord x))⁻¹ * (1
      / 2) + _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      S.scale x * (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 4) + _root_.deriv S.metricFn
      (radialCoord x) ^ 2 * S.scale x * (S.metricFn (radialCoord x))⁻¹ * (1 / 4) -
      radialCoord x * S.metricFn (radialCoord x) * (radialCoord x)⁻¹ + radialCoord x *
      S.metricFn (radialCoord x) * (radialCoord x)⁻¹ * S.scale x * (S.scale x)⁻¹ * (1 / 2)
      + radialCoord x * S.metricFn (radialCoord x) * (radialCoord x)⁻¹ * S.scale x *
      polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) + radialCoord x ^ 2 * S.metricFn
      (radialCoord x) * S.scale x * (S.scale x)⁻¹ * polarAngle x ^ 2 * (S.axialScale x)⁻¹ *
      (1 / 2) + radialCoord x ^ 2 * S.metricFn (radialCoord x) * S.scale x * (S.scale x)⁻¹
      ^ 2 * (-1 / 2) + radialCoord x ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ +
      radialCoord x ^ 2 * S.scale x * (S.scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹ *
      (S.axialScale x)⁻¹ * (-1 / 2) + radialCoord x ^ 4 * S.scale x * (S.scale x)⁻¹ ^ 2 *
      (S.axialScale x)⁻¹ * (1 / 2) - S.metricFn (radialCoord x) + S.metricFn (radialCoord
      x) * S.scale x * (S.scale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) * S.scale x *
      (S.scale x)⁻¹ ^ 2 * polarAngle x ^ 2 * (1 / 2) + S.metricFn (radialCoord x) * S.scale
      x * polarAngle x ^ 2 * (S.axialScale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) *
      S.scale x * (S.metricFn (radialCoord x))⁻¹ * _root_.deriv (_root_.deriv S.metricFn)
      (radialCoord x) * (1 / 4) + S.metricFn (radialCoord x) ^ 2 * S.scale x * (S.metricFn
      (radialCoord x))⁻¹ ^ 2 * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1
      / 4) + S.scale x * (S.scale x)⁻¹ ^ 2 * polarAngle x * (polarAngle x)⁻¹ * (-1 / 2) +
      (S.scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹ := by
  rw [CoordinateMetric.einsteinComp_def, ricci_tautau S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_tautau]
  ring_nf

/-- The azimuthal component of the Einstein tensor. -/
lemma einstein_phiphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 2) (Sum.inr 2) =
      -(_root_.deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2) +
      _root_.deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ * (1 / 2) + _root_.deriv S.metricFn (radialCoord
      x) * radialCoord x * S.metricFn (radialCoord x) * (S.scale x)⁻¹ * (S.metricFn
      (radialCoord x))⁻¹ * S.axialScale x * (1 / 2) + _root_.deriv S.metricFn (radialCoord
      x) * radialCoord x * (S.scale x)⁻¹ * S.axialScale x * (1 / 2) + _root_.deriv
      S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * (radialCoord x)⁻¹ *
      (S.metricFn (radialCoord x))⁻¹ * S.axialScale x * (1 / 2) + _root_.deriv S.metricFn
      (radialCoord x) ^ 2 * S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2
      * S.axialScale x * (-1 / 4) + _root_.deriv S.metricFn (radialCoord x) ^ 2 *
      (S.metricFn (radialCoord x))⁻¹ * S.axialScale x * (1 / 4) + radialCoord x *
      polarAngle x ^ 2 * S.metricFn (radialCoord x) * (radialCoord x)⁻¹ + radialCoord x *
      polarAngle x ^ 2 * S.metricFn (radialCoord x) * (radialCoord x)⁻¹ * S.axialScale x *
      (S.axialScale x)⁻¹ * (-1 / 2) + radialCoord x * S.metricFn (radialCoord x) *
      (radialCoord x)⁻¹ * (S.scale x)⁻¹ * S.axialScale x * (1 / 2) + radialCoord x ^ 2 *
      polarAngle x * (S.scale x)⁻¹ * (polarAngle x)⁻¹ + radialCoord x ^ 2 * polarAngle x *
      (S.scale x)⁻¹ * (polarAngle x)⁻¹ * S.axialScale x * (S.axialScale x)⁻¹ * (-1 / 2) -
      radialCoord x ^ 2 * polarAngle x ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ +
      radialCoord x ^ 2 * polarAngle x ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ *
      S.axialScale x * (S.axialScale x)⁻¹ * (1 / 2) + radialCoord x ^ 2 * S.metricFn
      (radialCoord x) * (S.scale x)⁻¹ ^ 2 * S.axialScale x * (-1 / 2) - radialCoord x ^ 4 *
      (S.scale x)⁻¹ ^ 2 + radialCoord x ^ 4 * (S.scale x)⁻¹ ^ 2 * S.axialScale x *
      (S.axialScale x)⁻¹ * (1 / 2) + polarAngle x * (S.scale x)⁻¹ ^ 2 * (polarAngle x)⁻¹ *
      S.axialScale x * (-1 / 2) - polarAngle x ^ 2 * S.metricFn (radialCoord x) +
      polarAngle x ^ 2 * S.metricFn (radialCoord x) * (S.scale x)⁻¹ ^ 2 * S.axialScale x *
      (1 / 2) + polarAngle x ^ 2 * S.metricFn (radialCoord x) * S.axialScale x *
      (S.axialScale x)⁻¹ * (1 / 2) + S.metricFn (radialCoord x) * (S.scale x)⁻¹ *
      S.axialScale x * (1 / 2) + S.metricFn (radialCoord x) * (S.metricFn (radialCoord
      x))⁻¹ * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.axialScale x * (1
      / 4) + S.metricFn (radialCoord x) ^ 2 * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.axialScale x * (1 / 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_phiphi S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_phiphi]
  ring_nf

/-!

## B. The off-diagonal components

-/

/-- The `(σ, τ)` component of the Einstein tensor, which is the Ricci component itself because
`g_{στ}` vanishes. -/
lemma einstein_sigmatau (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 1) =
      (polarAngle x)⁻¹ * radialCoord x * (S.scale x)⁻¹ -
        (polarAngle x)⁻¹ * (radialCoord x)⁻¹ := by
  rw [CoordinateMetric.einsteinComp_def, ricci_sigmatau S x hx hcont hd hf hf']
  simp only [toCoordinateMetric_gComp]
  simp [gComp, Sum.inr.injEq]

/-- The `(τ, σ)` component of the Einstein tensor, the mirror of `einstein_sigmatau`. -/
lemma einstein_tausigma (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 0) =
      (polarAngle x)⁻¹ * radialCoord x * (S.scale x)⁻¹ -
        (polarAngle x)⁻¹ * (radialCoord x)⁻¹ := by
  rw [CoordinateMetric.einsteinComp_def, ricci_tausigma S x hx hcont hd hf]
  simp only [toCoordinateMetric_gComp]
  simp [gComp, Sum.inr.injEq]
  ring


/-- Every off-diagonal Einstein component vanishes, except for the pair `(σ, τ)` and its mirror.
The Ricci component vanishes by `ricciComp_eq_zero_of_ne` and the metric component by the diagonal
shape of the chart. -/
lemma einsteinComp_eq_zero_of_ne (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hστ : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hτσ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.einsteinComp x σ ν = 0 := by
  rw [CoordinateMetric.einsteinComp_def,
    ricciComp_eq_zero_of_ne S x hx hcont hd hf hf' hσν hστ hτσ,
    toCoordinateMetric_gComp, gComp_off S x hσν]
  ring

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
