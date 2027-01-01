/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import Physlib.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Tables

/-!

# Derivatives of the paraboloidal Christoffel symbols

The radial derivatives of the static pair of Christoffel symbols, as the curvature components
require them.

## i. Overview

The Riemann components are built from `∂_μ Γ^ρ_{νσ}`. For the static pair of the paraboloidal chart
the closed forms `f'/(2f)`, `f f'/2` and `-f'/(2f)` depend on the radial coordinate `σ` alone, so
their derivative along `σ` is the ordinary derivative of a one-variable function.

Those three one-variable derivatives are the shared profile lemmas of `Metrics.Basic`, so the
lemmas here only identify the symbol with its closed form on a neighbourhood of the point, and then
hand the shared `HasDerivAt` to the chain rule of `SpaceTime.deriv_comp_coord`.

The three derivative lemmas below are stated with the eventual differentiability and nonvanishing
of `f` as hypotheses, because the closed forms are only valid where the chart is regular; that is
the same shape as the spheroidal chart's derivative layer.

## ii. Key results

- `ParaboloidalMetric.deriv_christoffel_ttsigma` : `∂_σ Γ^t_{tσ}` is the derivative of `f'/(2f)`.
- `ParaboloidalMetric.deriv_christoffel_sigmatt` : `∂_σ Γ^σ_{tt}` is the derivative of `f f'/2`.
- `ParaboloidalMetric.deriv_christoffel_sigmasigmasigma` : `∂_σ Γ^σ_{σσ}` is the derivative of
  `-f'/(2f)`.
- `ParaboloidalMetric.deriv_christoffel_phisigmaphi` : `∂_σ Γ^φ_{σφ} = -1/σ²`.
- `ParaboloidalMetric.deriv_christoffel_phitauphi` : `∂_τ Γ^φ_{τφ} = -1/τ²`.
- `ParaboloidalMetric.deriv_christoffel_sigmatautau` : `∂_σ Γ^σ_{ττ} = -(f'σ + f)`.
- `ParaboloidalMetric.deriv_christoffel_sigmaphiphi` : `∂_σ Γ^σ_{φφ} = -(f'σ + f)τ²`.
- The `_any` variants of the same seven lemmas state `∂_μ` in every direction `μ`, carrying the
  indicator `if μ = σ then 1 else 0` or `if μ = τ then 1 else 0` exactly as the Ricci trace needs
  it. `deriv_christoffel_sigmaphiphi_any` is the only one with two nonvanishing directions, since
  `Γ^σ_{φφ} = -fστ²` depends on both axial coordinates.
- `ParaboloidalMetric.deriv_christoffel_tausigmatau_any`, `deriv_christoffel_tautautau_any` and
  `deriv_christoffel_tauphiphi_any` : the three symbols with upper index `τ`, which are quotients
  by the scale `A² = σ² + τ²`.
- The four `_symm` lemmas restate the derivatives in the index order the Ricci trace uses.

## iii. Table of contents

- A. The static pair along the radial coordinate
- B. The axial symbols
- C. The symbols with upper index `τ`
- D. The index orders of the Ricci trace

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

## A. The static pair along the radial coordinate

-/

/-- `∂_μ Γ^t_{tσ} = d/dσ (f'/(2f))` in every direction `μ`. -/
lemma deriv_christoffel_ttsigma_any (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (hz : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inl i) (Sum.inr 0)) x =
      ((deriv (deriv S.metricFn) (radialCoord x) * (2 * S.metricFn (radialCoord x)) -
          deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn (radialCoord x)
          hf hf' hf0)
        μ
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_ttsigma S y i hdy hzy

/-- `∂_σ Γ^t_{tσ} = d/dσ (f'/(2f))`. -/
lemma deriv_christoffel_ttsigma (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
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
  rw [deriv_christoffel_ttsigma_any S x i hf hf0 hf' hd hz (Sum.inr 0)]
  simp

/-- `∂_μ Γ^μ_{tt} = d/dσ (f f'/2)` in every direction `μ`. -/
lemma deriv_christoffel_sigmatt_any (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      ((deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_metricFn_mul_derivFn_div_two S.metricFn
          (radialCoord x) hf hf')
        μ
  · filter_upwards [hd] with y hdy
    exact christoffel_sigmatt S y i hdy

/-- `∂_σ Γ^σ_{tt} = d/dσ (f f'/2)`. -/
lemma deriv_christoffel_sigmatt (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      (deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2 := by
  rw [deriv_christoffel_sigmatt_any S x i hf hf' hd (Sum.inr 0)]
  simp

/-- `∂_μ Γ^μ_{σσ} = d/dσ (-f'/(2f))` in every direction `μ`. -/
lemma deriv_christoffel_sigmasigmasigma_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (hz : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      ((-(deriv (deriv S.metricFn) (radialCoord x)) * (2 * S.metricFn (radialCoord x)) +
          deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_neg_derivFn_div_two_mul S.metricFn (radialCoord x)
          hf hf' hf0)
        μ
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_sigmasigmasigma S y hdy hzy

/-- `∂_σ Γ^σ_{σσ} = d/dσ (-f'/(2f))`. -/
lemma deriv_christoffel_sigmasigmasigma (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (hz : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      (-(deriv (deriv S.metricFn) (radialCoord x)) * (2 * S.metricFn (radialCoord x)) +
          deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2 := by
  rw [deriv_christoffel_sigmasigmasigma_any S x hf hf0 hf' hd hz (Sum.inr 0)]
  simp

/-!

## B. The axial symbols

The axial symbols are `1/σ` and `1/τ` on the regular chart, so near a regular point the symbol
agrees with the coordinate reciprocal and its radial derivative is the derivative of `x⁻¹`.

-/

/-- `∂_μ Γ^φ_{σφ} = -1/σ²` in every direction `μ`. -/
lemma deriv_christoffel_phisigmaphi_any (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      -(radialCoord x ^ 2)⁻¹ * (if μ = Sum.inr 0 then 1 else 0) := by
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hev : (fun y : SpaceTime 3 => radialCoord y * polarAngle y ^ 2 / S.axialScale y)
      =ᶠ[nhds x] (fun y : SpaceTime 3 => (radialCoord y)⁻¹) := by
    filter_upwards [(show ContinuousAt (fun y : SpaceTime 3 => radialCoord y) x from
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt).eventually_ne hσ,
      (show ContinuousAt (fun y : SpaceTime 3 => polarAngle y) x from
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x).continuousAt).eventually_ne hτ]
          with y hy hy'
    rw [axialScale]
    field_simp [hy, hy']
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ
    (Filter.Eventually.of_forall fun y => christoffel_phisigmaphi S y)]
  rw [show ∂_ μ (fun y : SpaceTime 3 =>
        radialCoord y * polarAngle y ^ 2 / S.axialScale y) x =
      ∂_ μ (fun y : SpaceTime 3 => (radialCoord y)⁻¹) x from
    SpaceTime.deriv_eq_of_eventuallyEq μ hev]
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => s⁻¹) (-(radialCoord x ^ 2)⁻¹) (Sum.inr 0) x
      (hasDerivAt_inv hσ) μ

/-- `∂_σ Γ^φ_{σφ} = -1/σ²`. -/
lemma deriv_christoffel_phisigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      -(radialCoord x ^ 2)⁻¹ := by
  rw [deriv_christoffel_phisigmaphi_any S x hx (Sum.inr 0)]
  simp

/-- `∂_μ Γ^φ_{τφ} = -1/τ²` in every direction `μ`. -/
lemma deriv_christoffel_phitauphi_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      -(polarAngle x ^ 2)⁻¹ * (if μ = Sum.inr 1 then 1 else 0) := by
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hev : (fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y / S.axialScale y)
      =ᶠ[nhds x] (fun y : SpaceTime 3 => (polarAngle y)⁻¹) := by
    filter_upwards [(show ContinuousAt (fun y : SpaceTime 3 => radialCoord y) x from
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt).eventually_ne hσ,
      (show ContinuousAt (fun y : SpaceTime 3 => polarAngle y) x from
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x).continuousAt).eventually_ne hτ]
          with y hy hy'
    rw [axialScale]
    field_simp [hy, hy']
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ
    (Filter.Eventually.of_forall fun y => christoffel_phitauphi S y)]
  rw [show ∂_ μ (fun y : SpaceTime 3 =>
        radialCoord y ^ 2 * polarAngle y / S.axialScale y) x =
      ∂_ μ (fun y : SpaceTime 3 => (polarAngle y)⁻¹) x from
    SpaceTime.deriv_eq_of_eventuallyEq μ hev]
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => s⁻¹) (-(polarAngle x ^ 2)⁻¹) (Sum.inr 1) x
      (hasDerivAt_inv hτ) μ

/-- `∂_τ Γ^φ_{τφ} = -1/τ²`. -/
lemma deriv_christoffel_phitauphi (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) :
    ∂_ (Sum.inr 1) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      -(polarAngle x ^ 2)⁻¹ := by
  rw [deriv_christoffel_phitauphi_any S x hx (Sum.inr 1)]
  simp

/-- `∂_μ Γ^σ_{ττ} = -(f'σ + f) [μ = σ]` in every direction `μ`. -/
lemma deriv_christoffel_sigmatautau_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      (-(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x))) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ
    (Filter.Eventually.of_forall fun y => christoffel_sigmatautau S y)]
  have hd : HasDerivAt (S.metricFn * id) _ (radialCoord x) :=
    hf.hasDerivAt.mul (hasDerivAt_id (radialCoord x))
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -1 * (S.metricFn s * s)) _ (Sum.inr 0) x
      (hd.const_mul (-1)) μ

/-- `∂_σ Γ^σ_{ττ} = -(f'σ + f)`. -/
lemma deriv_christoffel_sigmatautau (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      -(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) := by
  rw [deriv_christoffel_sigmatautau_any S x hf (Sum.inr 0)]
  simp

/-- `∂_μ Γ^σ_{φφ}` in every direction `μ`: `-(f'σ + f)τ²` along `σ` and `-2fστ` along `τ`. -/
lemma deriv_christoffel_sigmaphiphi_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      (-(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) *
          polarAngle x ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (-(2 * S.metricFn (radialCoord x) * radialCoord x * polarAngle x)) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ
    (Filter.Eventually.of_forall fun y => christoffel_sigmaphiphi S y)]
  have hfun : (fun y : SpaceTime 3 =>
        -(S.metricFn (radialCoord y) * radialCoord y * polarAngle y ^ 2)) =
      fun y => -(S.metricFn (radialCoord y) * radialCoord y) * polarAngle y ^ 2 := by
    funext y
    ring
  have hF : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      -(S.metricFn (radialCoord y) * radialCoord y)) x :=
    ((hf.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).mul
      (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x)).neg
  have hG : DifferentiableAt ℝ (fun y : SpaceTime 3 => polarAngle y ^ 2) x :=
    (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x).pow 2
  rw [hfun, SpaceTime.deriv_mul_apply μ hF hG]
  have hF' : ∂_ μ (fun y : SpaceTime 3 =>
      -(S.metricFn (radialCoord y) * radialCoord y)) x =
      -(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) *
        (if μ = Sum.inr 0 then 1 else 0) := by
    have hd : HasDerivAt (S.metricFn * id) _ (radialCoord x) :=
      hf.hasDerivAt.mul (hasDerivAt_id (radialCoord x))
    simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => -1 * (S.metricFn s * s)) _ (Sum.inr 0) x
        (hd.const_mul (-1)) μ
  have hG' : ∂_ μ (fun y : SpaceTime 3 => polarAngle y ^ 2) x =
      (2 * polarAngle x) * (if μ = Sum.inr 1 then 1 else 0) := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * polarAngle x) (polarAngle x) := by
      simpa using hasDerivAt_pow 2 (polarAngle x)
    simpa [polarAngle] using
      SpaceTime.deriv_comp_coord (fun t : ℝ => t ^ 2) (2 * polarAngle x) (Sum.inr 1) x hp μ
  have hsplit : ∀ (p : Prop) [Decidable p] (c : ℝ),
      (if p then c else 0) = c * (if p then 1 else 0) := by
    intro p _ c
    by_cases hp : p <;> simp [hp]
  rw [hF', hG', hsplit (μ = Sum.inr 0), hsplit (μ = Sum.inr 1)]
  ring

/-- `∂_σ Γ^σ_{φφ} = -(f'σ + f)τ²`. -/
lemma deriv_christoffel_sigmaphiphi (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      -(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) *
        polarAngle x ^ 2 := by
  rw [deriv_christoffel_sigmaphiphi_any S x hf (Sum.inr 0)]
  simp

/-!

## C. The symbols with upper index `τ`

The three symbols `Γ^τ_{στ} = σ/A²`, `Γ^τ_{ττ} = τ/A²` and `Γ^τ_{φφ} = -σ²τ/A²` are quotients by
the scale `A² = σ² + τ²`, so their derivatives follow from the quotient rule
`SpaceTime.deriv_div` once the derivatives of the numerator and of the scale are known.

-/

/-- `∂_μ (σ² + τ²)`: `2σ` along `σ`, `2τ` along `τ` and zero elsewhere. -/
lemma deriv_scale_any (S : ParaboloidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then 2 * radialCoord x else 0) +
        (if μ = Sum.inr 1 then 2 * polarAngle x else 0) := by
  rcases μ with i | j
  · fin_cases i
    simpa [scale] using deriv_scale_other S x (Sum.inl 0) (by simp) (by simp)
  · fin_cases j
    · simpa [scale, mul_comm] using deriv_scale_radial S x
    · simpa [scale, mul_comm] using deriv_scale_polar S x
    · simpa [scale] using deriv_scale_other S x (Sum.inr 2) (by simp) (by simp)

/-- `∂_μ Γ^τ_{στ}`: `(τ² - σ²)/A⁴` along `σ` and `-2στ/A⁴` along `τ`. -/
lemma deriv_christoffel_tausigmatau_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        (polarAngle x ^ 2 - radialCoord x ^ 2) / S.scale x ^ 2
      else if μ = Sum.inr 1 then
        -(2 * radialCoord x * polarAngle x) / S.scale x ^ 2
      else 0) := by
  have hA : S.scale x ≠ 0 := hx.2.1
  have hA' : radialCoord x ^ 2 + polarAngle x ^ 2 ≠ 0 := by simpa [scale] using hA
  have hscale : DifferentiableAt ℝ (fun y : SpaceTime 3 => S.scale y) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).pow 2).add
      ((Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x).pow 2)
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ
    (Filter.Eventually.of_forall fun y => christoffel_tausigmatau S y)]
  rw [SpaceTime.deriv_div μ
    (show DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y) x from
      Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x) hscale hA]
  have hn : ∀ μ : Fin 1 ⊕ Fin 3,
      ∂_ μ (fun y : SpaceTime 3 => radialCoord y) x = (if μ = Sum.inr 0 then 1 else 0) := by
    intro μ
    simpa [radialCoord] using SpaceTime.deriv_coord_apply μ (Sum.inr 0) x
  rw [hn, deriv_scale_any]
  rcases μ with i | j
  · fin_cases i
    simp
  · fin_cases j <;> simp [scale] <;> field_simp [hA']
    ring

/-- `∂_μ Γ^τ_{ττ}`: `-2στ/A⁴` along `σ` and `(σ² - τ²)/A⁴` along `τ`. -/
lemma deriv_christoffel_tautautau_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        -(2 * radialCoord x * polarAngle x) / S.scale x ^ 2
      else if μ = Sum.inr 1 then
        (radialCoord x ^ 2 - polarAngle x ^ 2) / S.scale x ^ 2
      else 0) := by
  have hA : S.scale x ≠ 0 := hx.2.1
  have hA' : radialCoord x ^ 2 + polarAngle x ^ 2 ≠ 0 := by simpa [scale] using hA
  have hscale : DifferentiableAt ℝ (fun y : SpaceTime 3 => S.scale y) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).pow 2).add
      ((Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x).pow 2)
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ
    (Filter.Eventually.of_forall fun y => christoffel_tautautau S y)]
  rw [SpaceTime.deriv_div μ
    (show DifferentiableAt ℝ (fun y : SpaceTime 3 => polarAngle y) x from
      Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x) hscale hA]
  have hn : ∀ μ : Fin 1 ⊕ Fin 3,
      ∂_ μ (fun y : SpaceTime 3 => polarAngle y) x = (if μ = Sum.inr 1 then 1 else 0) := by
    intro μ
    simpa [polarAngle] using SpaceTime.deriv_coord_apply μ (Sum.inr 1) x
  rw [hn, deriv_scale_any]
  rcases μ with i | j
  · fin_cases i
    simp
  · fin_cases j <;> simp [scale] <;> field_simp [hA']
    ring

/-- `∂_μ Γ^τ_{φφ}`: `-2στ³/A⁴` along `σ` and `-σ²(σ² - τ²)/A⁴` along `τ`. -/
lemma deriv_christoffel_tauphiphi_any (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        -(2 * radialCoord x * polarAngle x ^ 3) / S.scale x ^ 2
      else if μ = Sum.inr 1 then
        -(radialCoord x ^ 2 * (radialCoord x ^ 2 - polarAngle x ^ 2)) / S.scale x ^ 2
      else 0) := by
  have hA : S.scale x ≠ 0 := hx.2.1
  have hA' : radialCoord x ^ 2 + polarAngle x ^ 2 ≠ 0 := by simpa [scale] using hA
  have hscale : DifferentiableAt ℝ (fun y : SpaceTime 3 => S.scale y) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).pow 2).add
      ((Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x).pow 2)
  have hcf : (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) =ᶠ[nhds x]
      fun y => -(radialCoord y ^ 2 * polarAngle y) / S.scale y := by
    filter_upwards with y
    rw [christoffel_tauphiphi S y]
    ring
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ hcf]
  rw [SpaceTime.deriv_div μ (by
      show DifferentiableAt ℝ (fun y : SpaceTime 3 => -(radialCoord y ^ 2 * polarAngle y)) x
      exact (((Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).pow 2).mul
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)).neg) hscale hA]
  have hnum : ∀ μ : Fin 1 ⊕ Fin 3,
      ∂_ μ (fun y : SpaceTime 3 => -(radialCoord y ^ 2 * polarAngle y)) x =
        (if μ = Sum.inr 0 then -(2 * radialCoord x * polarAngle x) else 0) +
          (if μ = Sum.inr 1 then -(radialCoord x ^ 2) else 0) := by
    intro μ
    rw [SpaceTime.deriv_neg_apply, SpaceTime.deriv_mul_apply (μ := μ)
      (f := fun y : SpaceTime 3 => radialCoord y ^ 2)
      (g := fun y : SpaceTime 3 => polarAngle y)
      ((Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).pow 2)
        (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)]
    have hs : ∂_ μ (fun y : SpaceTime 3 => radialCoord y ^ 2) x =
        (if μ = Sum.inr 0 then 2 * radialCoord x else 0) := by
      simpa [radialCoord] using deriv_sq_coord x (Sum.inr 0) μ
    have hp : ∂_ μ (fun y : SpaceTime 3 => polarAngle y) x =
        (if μ = Sum.inr 1 then 1 else 0) := by
      simpa [polarAngle] using SpaceTime.deriv_coord_apply μ (Sum.inr 1) x
    rw [hs, hp]
    rcases μ with i | j
    · fin_cases i
      simp
    · fin_cases j <;> simp
  rw [hnum, deriv_scale_any]
  rcases μ with i | j
  · fin_cases i
    simp
  · fin_cases j <;> simp [scale] <;> field_simp [hA']
    all_goals ring

/-!

## D. The index orders of the Ricci trace

The Ricci trace differentiates some symbols in the opposite index order; the connection is
symmetric in its two lower indices, so those derivatives agree.

-/

/-- The order `Γ^t_{μt}` of the trace differentiates as `Γ^t_{tμ}`. -/
lemma deriv_christoffel_ttsigma_symm (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inr 0) (Sum.inl i)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inl i) (Sum.inr 0)) x := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inl i) (Sum.inr 0)
      (Sum.inl i)))]

/-- The order `Γ^τ_{τσ}` of the trace differentiates as `Γ^τ_{στ}`. -/
lemma deriv_christoffel_tausigmatau_symm (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) x := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 0)))]

/-- The order `Γ^φ_{σφ}` of the trace differentiates as `Γ^φ_{σφ}`. -/
lemma deriv_christoffel_phisigmaphi_symm (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2) (Sum.inr 2)
      (Sum.inr 0)))]

/-- The order `Γ^φ_{τφ}` of the trace differentiates as `Γ^φ_{τφ}`. -/
lemma deriv_christoffel_phitauphi_symm (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2) (Sum.inr 2)
      (Sum.inr 1)))]

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
