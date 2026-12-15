/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Coordinate derivatives of the static paraboloidal metric

The partial derivatives of the four nonvanishing paraboloidal components, recorded along each chart
direction.

## i. Overview

Both scales of the paraboloidal chart are polynomials in the two coordinates, `A² = σ² + τ²` and
`B² = σ²τ²`, so every derivative below is a polynomial derivative and no trigonometric identity
enters. The static pair `g_tt = -f(σ)` and `g_σσ = f(σ)⁻¹` behaves as in every other chart of the
family.

The directions are fixed rather than carried as a Kronecker symbol: the Christoffel symbols and the
curvature components are stated in named directions, and a conditional in the derivative's
right-hand side would propagate into every one of them. The squared coordinate profiles themselves
are differentiated once in `Metrics.deriv_sq_coord`, which this file reuses.

## ii. Key results

- `Metrics.differentiableAt_coord` : every coordinate of the spacetime is differentiable,
  which is the statement about `σ` and `τ` here.
- `ParaboloidalMetric.deriv_gComp_tt_radial`, `deriv_gComp_sigmasigma_radial` : the static pair.
- `ParaboloidalMetric.deriv_gComp_tautau_radial`, `deriv_gComp_tautau_polar` : the
  derivatives of `A² = σ² + τ²`, namely `2σ` and `2τ`.
- `ParaboloidalMetric.deriv_gComp_phiphi_radial`, `deriv_gComp_phiphi_polar` : the derivatives of
  `B² = σ²τ²`, namely `2στ²` and `2σ²τ`.

## iii. Table of contents

- A. The coordinate projections
- B. The static pair
- C. The two scales

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## B. The static pair

The time-time and radial components are the ones every chart of the family shares.

-/

/-- The derivative of `g_tt` along the radial coordinate. -/
lemma deriv_gComp_tt_radial (S : ParaboloidalMetric) {x : SpaceTime 3} (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h (Sum.inr 0)

/-- The derivative of `g_σσ` along the radial coordinate. -/
lemma deriv_gComp_sigmasigma_radial (S : ParaboloidalMetric) {x : SpaceTime 3}
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_sigmasigma S y)]
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h (Sum.inr 0)

/-!

## C. The two scales

`A² = σ² + τ²` is differentiated along each coordinate, and `B² = σ²τ²` follows from it by the
product rule.

-/

/-- `∂_σ (σ² + τ²) = 2σ`. -/
lemma deriv_gComp_tautau_radial (S : ParaboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      2 * radialCoord x := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_tautau S y)]
  rw [show S.scale = fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2 from rfl]
  rw [SpaceTime.deriv_add_at (μ := Sum.inr 0)
    (f := fun y : SpaceTime 3 => radialCoord y ^ 2)
    (g := fun y : SpaceTime 3 => polarAngle y ^ 2)
    ((differentiableAt_coord (Sum.inr 0) x).pow 2) ((differentiableAt_coord (Sum.inr 1) x).pow 2)]
  simp [deriv_sq_coord, radialCoord, polarAngle]

/-- `∂_τ (σ² + τ²) = 2τ`. -/
lemma deriv_gComp_tautau_polar (S : ParaboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      2 * polarAngle x := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1)
    (Filter.Eventually.of_forall fun y => gComp_tautau S y)]
  rw [show S.scale = fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2 from rfl]
  rw [SpaceTime.deriv_add_at (μ := Sum.inr 1)
    (f := fun y : SpaceTime 3 => radialCoord y ^ 2)
    (g := fun y : SpaceTime 3 => polarAngle y ^ 2)
    ((differentiableAt_coord (Sum.inr 0) x).pow 2) ((differentiableAt_coord (Sum.inr 1) x).pow 2)]
  simp [deriv_sq_coord, radialCoord, polarAngle]

/-- `∂_σ (σ²τ²) = 2στ²`. -/
lemma deriv_gComp_phiphi_radial (S : ParaboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      2 * radialCoord x * polarAngle x ^ 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  rw [show S.axialScale = fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2 from rfl]
  rw [SpaceTime.deriv_mul_at (μ := Sum.inr 0)
    (f := fun y : SpaceTime 3 => radialCoord y ^ 2)
    (g := fun y : SpaceTime 3 => polarAngle y ^ 2)
    ((differentiableAt_coord (Sum.inr 0) x).pow 2) ((differentiableAt_coord (Sum.inr 1) x).pow 2)]
  simp [deriv_sq_coord, radialCoord, polarAngle]

/-- `∂_τ (σ²τ²) = 2σ²τ`. -/
lemma deriv_gComp_phiphi_polar (S : ParaboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      radialCoord x ^ 2 * (2 * polarAngle x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1)
    (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  rw [show S.axialScale = fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2 from rfl]
  rw [SpaceTime.deriv_mul_at (μ := Sum.inr 1)
    (f := fun y : SpaceTime 3 => radialCoord y ^ 2)
    (g := fun y : SpaceTime 3 => polarAngle y ^ 2)
    ((differentiableAt_coord (Sum.inr 0) x).pow 2) ((differentiableAt_coord (Sum.inr 1) x).pow 2)]
  simp [deriv_sq_coord, radialCoord, polarAngle]

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
