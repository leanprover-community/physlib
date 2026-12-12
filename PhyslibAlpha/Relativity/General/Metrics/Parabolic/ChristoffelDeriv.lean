/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Parabolic.Christoffel
import Mathlib.Tactic.Ring

/-!

# Derivatives of the parabolic Christoffel symbols

The radial derivatives of the static pair of Christoffel symbols, as the curvature components
require them.

## i. Overview

The Riemann components are built from `∂_μ Γ^ρ_{νσ}`. For the static pair of the parabolic chart
the closed forms `f'/(2f)`, `f f'/2` and `-f'/(2f)` depend on the radial coordinate `σ` alone, so
their derivative along `σ` is the ordinary derivative of a one-variable function.

Those three one-variable derivatives are the shared profile lemmas of `Metrics.Basic`, so the
lemmas here only identify the symbol with its closed form on a neighbourhood of the point, and then
hand the shared `HasDerivAt` to the chain rule of `SpaceTime.deriv_comp_coord`.

The three derivative lemmas below are stated with the eventual differentiability and nonvanishing
of `f` as hypotheses, because the closed forms are only valid where the chart is regular; that is
the same shape as the spheroidal chart's derivative layer.

## ii. Key results

- `ParabolicMetric.deriv_christoffel_ttr` : `∂_σ Γ^t_{tσ}` is the derivative of `f'/(2f)`.
- `ParabolicMetric.deriv_christoffel_rtt` : `∂_σ Γ^σ_{tt}` is the derivative of `f f'/2`.
- `ParabolicMetric.deriv_christoffel_rrr` : `∂_σ Γ^σ_{σσ}` is the derivative of `-f'/(2f)`.
- `ParabolicMetric.deriv_christoffel_phiphir` : `∂_σ Γ^φ_{στ} = -1/σ²`.
- `ParabolicMetric.deriv_christoffel_phiphitheta` : `∂_τ Γ^φ_{τφ} = -1/τ²`.
- `ParabolicMetric.deriv_christoffel_rthetatheta` : `∂_σ Γ^σ_{ττ} = -(f'σ + f)`.
- `ParabolicMetric.deriv_christoffel_rphiphi` : `∂_σ Γ^σ_{φφ} = -(f'σ + f)τ²`.
- The `_any` variants of the same seven lemmas state `∂_μ` in every direction `μ`, carrying the
  indicator `if μ = σ then 1 else 0` or `if μ = τ then 1 else 0` exactly as the Ricci trace needs
  it. `deriv_christoffel_rphiphi_any` is the only one with two nonvanishing directions, since
  `Γ^σ_{φφ} = -fστ²` depends on both axial coordinates.

## iii. Table of contents

- A. The static pair along the radial coordinate
- B. The axial symbols

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Parabolic

namespace ParabolicMetric

/-!

## A. The static pair along the radial coordinate

-/

/-- `∂_μ Γ^t_{tσ} = d/dσ (f'/(2f))` in every direction `μ`. -/
lemma deriv_christoffel_ttr_any (S : ParabolicMetric) (x : SpaceTime 3) (i : Fin 1)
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
  rw [SpaceTime.deriv_congr_nhds μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn (radialCoord x)
          hf hf' hf0)
        μ
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_ttr S y i hdy hzy

/-- `∂_σ Γ^t_{tσ} = d/dσ (f'/(2f))`. -/
lemma deriv_christoffel_ttr (S : ParabolicMetric) (x : SpaceTime 3) (i : Fin 1)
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
  rw [deriv_christoffel_ttr_any S x i hf hf0 hf' hd hz (Sum.inr 0)]
  simp

/-- `∂_μ Γ^μ_{tt} = d/dσ (f f'/2)` in every direction `μ`. -/
lemma deriv_christoffel_rtt_any (S : ParabolicMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      ((deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_metricFn_mul_derivFn_div_two S.metricFn
          (radialCoord x) hf hf')
        μ
  · filter_upwards [hd] with y hdy
    exact christoffel_rtt S y i hdy

/-- `∂_σ Γ^σ_{tt} = d/dσ (f f'/2)`. -/
lemma deriv_christoffel_rtt (S : ParabolicMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      (deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2 := by
  rw [deriv_christoffel_rtt_any S x i hf hf' hd (Sum.inr 0)]
  simp

/-- `∂_μ Γ^μ_{σσ} = d/dσ (-f'/(2f))` in every direction `μ`. -/
lemma deriv_christoffel_rrr_any (S : ParabolicMetric) (x : SpaceTime 3)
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
  rw [SpaceTime.deriv_congr_nhds μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_neg_derivFn_div_two_mul S.metricFn (radialCoord x)
          hf hf' hf0)
        μ
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_rrr S y hdy hzy

/-- `∂_σ Γ^σ_{σσ} = d/dσ (-f'/(2f))`. -/
lemma deriv_christoffel_rrr (S : ParabolicMetric) (x : SpaceTime 3)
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
  rw [deriv_christoffel_rrr_any S x hf hf0 hf' hd hz (Sum.inr 0)]
  simp

/-!

## B. The axial symbols

The axial symbols are `1/σ` and `1/τ` on the regular chart, so near a regular point the symbol
agrees with the coordinate reciprocal and its radial derivative is the derivative of `x⁻¹`.

-/

/-- `∂_μ Γ^φ_{φσ} = -1/σ²` in every direction `μ`. -/
lemma deriv_christoffel_phiphir_any (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      -(radialCoord x ^ 2)⁻¹ * (if μ = Sum.inr 0 then 1 else 0) := by
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hev : (fun y : SpaceTime 3 => radialCoord y * polarAngle y ^ 2 / S.axialScale y)
      =ᶠ[nhds x] (fun y : SpaceTime 3 => (radialCoord y)⁻¹) := by
    filter_upwards [(differentiableAt_radialCoord x).continuousAt.eventually_ne hσ,
      (differentiableAt_polarAngle x).continuousAt.eventually_ne hτ] with y hy hy'
    rw [axialScale]
    field_simp [hy, hy']
  rw [SpaceTime.deriv_congr_nhds μ
    (Filter.Eventually.of_forall fun y => christoffel_phiphir S y)]
  rw [show ∂_ μ (fun y : SpaceTime 3 =>
        radialCoord y * polarAngle y ^ 2 / S.axialScale y) x =
      ∂_ μ (fun y : SpaceTime 3 => (radialCoord y)⁻¹) x from
    SpaceTime.deriv_congr_nhds μ hev]
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => s⁻¹) (-(radialCoord x ^ 2)⁻¹) (Sum.inr 0) x
      (hasDerivAt_inv hσ) μ

/-- `∂_σ Γ^φ_{στ} = -1/σ²`. -/
lemma deriv_christoffel_phiphir (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      -(radialCoord x ^ 2)⁻¹ := by
  rw [deriv_christoffel_phiphir_any S x hx (Sum.inr 0)]
  simp

/-- `∂_μ Γ^φ_{φτ} = -1/τ²` in every direction `μ`. -/
lemma deriv_christoffel_phiphitheta_any (S : ParabolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      -(polarAngle x ^ 2)⁻¹ * (if μ = Sum.inr 1 then 1 else 0) := by
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  have hev : (fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y / S.axialScale y)
      =ᶠ[nhds x] (fun y : SpaceTime 3 => (polarAngle y)⁻¹) := by
    filter_upwards [(differentiableAt_radialCoord x).continuousAt.eventually_ne hσ,
      (differentiableAt_polarAngle x).continuousAt.eventually_ne hτ] with y hy hy'
    rw [axialScale]
    field_simp [hy, hy']
  rw [SpaceTime.deriv_congr_nhds μ
    (Filter.Eventually.of_forall fun y => christoffel_phiphitheta S y)]
  rw [show ∂_ μ (fun y : SpaceTime 3 =>
        radialCoord y ^ 2 * polarAngle y / S.axialScale y) x =
      ∂_ μ (fun y : SpaceTime 3 => (polarAngle y)⁻¹) x from
    SpaceTime.deriv_congr_nhds μ hev]
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => s⁻¹) (-(polarAngle x ^ 2)⁻¹) (Sum.inr 1) x
      (hasDerivAt_inv hτ) μ

/-- `∂_τ Γ^φ_{τφ} = -1/τ²`. -/
lemma deriv_christoffel_phiphitheta (S : ParabolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) :
    ∂_ (Sum.inr 1) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      -(polarAngle x ^ 2)⁻¹ := by
  rw [deriv_christoffel_phiphitheta_any S x hx (Sum.inr 1)]
  simp

/-- `∂_μ Γ^σ_{ττ} = -(f'σ + f) [μ = σ]` in every direction `μ`. -/
lemma deriv_christoffel_rthetatheta_any (S : ParabolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      (-(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x))) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ
    (Filter.Eventually.of_forall fun y => christoffel_rthetatheta S y)]
  have hd : HasDerivAt (S.metricFn * id) _ (radialCoord x) :=
    hf.hasDerivAt.mul (hasDerivAt_id (radialCoord x))
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -1 * (S.metricFn s * s)) _ (Sum.inr 0) x
      (hd.const_mul (-1)) μ

/-- `∂_σ Γ^σ_{ττ} = -(f'σ + f)`. -/
lemma deriv_christoffel_rthetatheta (S : ParabolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      -(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) := by
  rw [deriv_christoffel_rthetatheta_any S x hf (Sum.inr 0)]
  simp

/-- `∂_μ Γ^σ_{φφ}` in every direction `μ`: `-(f'σ + f)τ²` along `σ` and `-2fστ` along `τ`. -/
lemma deriv_christoffel_rphiphi_any (S : ParabolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      (-(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) *
          polarAngle x ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (-(2 * S.metricFn (radialCoord x) * radialCoord x * polarAngle x)) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ
    (Filter.Eventually.of_forall fun y => christoffel_rphiphi S y)]
  have hfun : (fun y : SpaceTime 3 =>
        -(S.metricFn (radialCoord y) * radialCoord y * polarAngle y ^ 2)) =
      fun y => -(S.metricFn (radialCoord y) * radialCoord y) * polarAngle y ^ 2 := by
    funext y
    ring
  have hF : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      -(S.metricFn (radialCoord y) * radialCoord y)) x :=
    ((hf.comp x (differentiableAt_radialCoord x)).mul (differentiableAt_radialCoord x)).neg
  have hG : DifferentiableAt ℝ (fun y : SpaceTime 3 => polarAngle y ^ 2) x :=
    (differentiableAt_polarAngle x).pow 2
  rw [hfun, SpaceTime.deriv_mul_at μ hF hG]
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
lemma deriv_christoffel_rphiphi (S : ParabolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      -(deriv S.metricFn (radialCoord x) * radialCoord x + S.metricFn (radialCoord x)) *
        polarAngle x ^ 2 := by
  rw [deriv_christoffel_rphiphi_any S x hf (Sum.inr 0)]
  simp

end ParabolicMetric

end Metrics.Parabolic

end GeneralRelativity
