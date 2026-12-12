/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Hyperbolic.Tables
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

The seven angular symbols of section C carry an upper angular index, so they depend on both chart
angles and are quotients by the scale `A²` or by the axial scale `B²`. Their derivatives come from
the quotient rule `SpaceTime.deriv_div_at` together with the derivatives of the two scales and of
the elementary factors `sinh μ cosh μ` and `sin ν cos ν`. The sign of the `ν`-derivative of
`A² = a²(cosh²μ - sin²ν)` is the only difference against the prolate spheroidal chart, and it
flips every `ν`-derivative of the angular symbols.

## ii. Key results

- `HyperbolicMetric.deriv_christoffel_ttr`, `deriv_christoffel_rtt`, `deriv_christoffel_rrr` :
  `∂_μ` of the three static symbols, and the `_any` variants stated in every direction `μ`.
- `HyperbolicMetric.deriv_christoffel_time` : the derivative along `t` of any symbol, which
  vanishes because no closed form depends on `t`.
- `HyperbolicMetric.deriv_christoffel_thetather`, `deriv_christoffel_thetathetatheta`,
  `deriv_christoffel_thetaphiphi`, `deriv_christoffel_rthetatheta`, `deriv_christoffel_rphiphi`,
  `deriv_christoffel_phiphir`, `deriv_christoffel_phiphitheta` : the derivatives of the seven
  angular symbols, along both angular coordinates.

## iii. Table of contents

- A. The static pair along the radial coordinate
- B. The time derivative
- C. The angular symbols along both coordinates

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.4). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Hyperbolic

-- The script of section C closes the two direction cases with different tactics, so the linters
-- report the branches that do not apply to a particular direction.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace HyperbolicMetric

/-!

## A. The static pair along the radial coordinate

-/

/-- `∂_μ Γ^t_{tμ} = d/dμ (f'/(2f))` in every direction `μ`. -/
lemma deriv_christoffel_ttr_any (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1)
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
        (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn
          (radialCoord x) hf hf' hf0)
        μ
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_ttr S y i hdy hzy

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
  rw [deriv_christoffel_ttr_any S x i hf hf0 hf' hd hz (Sum.inr 0)]
  simp

/-- `∂_μ Γ^μ_{tt} = d/dμ (f f'/2)` in every direction `μ`. -/
lemma deriv_christoffel_rtt_any (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1)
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
          (radialCoord x) hf hf') μ
  · filter_upwards [hd] with y hdy
    exact christoffel_rtt S y i hdy

/-- `∂_ξ Γ^ξ_{tt} = d/dξ (f f'/2)`. -/
lemma deriv_christoffel_rtt (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      (deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2 := by
  rw [deriv_christoffel_rtt_any S x i hf hf' hd (Sum.inr 0)]
  simp

/-- `∂_μ Γ^μ_{μμ} = d/dμ (-f'/(2f))` in every direction `μ`. -/
lemma deriv_christoffel_rrr_any (S : HyperbolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y))
    (hz : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      ((-(deriv (deriv S.metricFn) (radialCoord x)) * (2 * S.metricFn (radialCoord x)) -
          -(deriv S.metricFn (radialCoord x)) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ ?_]
  · simpa [radialCoord] using
      SpaceTime.deriv_comp_coord (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) _
        (Sum.inr 0) x
        (GeneralRelativity.Metrics.hasDerivAt_neg_derivFn_div_two_mul S.metricFn
          (radialCoord x) hf hf' hf0)
        μ
  · filter_upwards [hd, hz] with y hdy hzy
    exact christoffel_rrr S y hdy hzy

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
  rw [deriv_christoffel_rrr_any S x hf hf0 hf' hd hz (Sum.inr 0)]
  simp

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

/-!

## C. The angular symbols along both coordinates

The derivations are collected in two layers: the differentiability of the two scales, the two
elementary products and the derivatives of those products, then the seven symbols themselves.

-/

lemma differentiableAt_scale (S : HyperbolicMetric) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.scale y) x := by
  simp only [scale]
  exact (differentiableAt_const _).mul
    (((Real.differentiableAt_cosh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).sub
      ((Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2))

lemma differentiableAt_axialScale (S : HyperbolicMetric) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.axialScale y) x := by
  simp only [axialScale]
  exact (differentiableAt_const _).mul
    (((Real.differentiableAt_cosh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).mul
      ((Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2))

lemma differentiableAt_sinh_cosh (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y)) x :=
  (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).mul
    (Real.differentiableAt_cosh.comp x (differentiableAt_coord (Sum.inr 0) x))

lemma differentiableAt_sin_cos (x : SpaceTime 3) :
    DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y)) x :=
  (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).mul
    (Real.differentiableAt_cos.comp x (differentiableAt_coord (Sum.inr 1) x))

/-- `∂_μ (sinh μ cosh μ) = (cosh²μ + sinh²μ)` along the radial coordinate, and zero otherwise. -/
lemma deriv_sinh_cosh_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 =>
        Real.sinh (radialCoord y) * Real.cosh (radialCoord y)) x =
      (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have hφ : HasDerivAt (fun s : ℝ => Real.sinh s * Real.cosh s)
      (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) (radialCoord x) := by
    have h := (Real.hasDerivAt_sinh (radialCoord x)).mul (Real.hasDerivAt_cosh (radialCoord x))
    convert h using 1
    ring
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sinh s * Real.cosh s) _ (Sum.inr 0) x hφ μ

/-- `∂_μ (sin ν cos ν) = (cos²ν - sin²ν)` along `ν`, and zero otherwise. -/
lemma deriv_sin_cos_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y)) x =
      (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2) *
        (if μ = Sum.inr 1 then 1 else 0) := by
  have hφ : HasDerivAt (fun p : ℝ => Real.sin p * Real.cos p)
      (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2) (polarAngle x) := by
    have h := (Real.hasDerivAt_sin (polarAngle x)).mul (Real.hasDerivAt_cos (polarAngle x))
    convert h using 1
    ring
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun p : ℝ => Real.sin p * Real.cos p) _ (Sum.inr 1) x hφ μ

/-- `∂_μ Γ^ν_{νμ}` for `Γ^ν_{νμ} = a² cosh μ sinh μ/A²`. -/
lemma deriv_christoffel_thetather (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              S.scale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
            (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) * Real.cosh (radialCoord y)) /
        S.scale y := by
    funext y
    simp [christoffel]
    ring
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sinh (radialCoord y) * Real.cosh (radialCoord y))) x :=
    (differentiableAt_const _).mul (differentiableAt_sinh_cosh x)
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_scale S x) hx.2.1,
    SpaceTime.deriv_const_mul_at μ (S.a ^ 2) (differentiableAt_sinh_cosh x),
    deriv_sinh_cosh_any, deriv_scale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> field_simp [hx.2.1] <;> ring

/-- `∂_μ Γ^ν_{νν}` for `Γ^ν_{νν} = -a² sin ν cos ν/A²`. -/
lemma deriv_christoffel_thetathetatheta (S : HyperbolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) *
            (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (-(S.a ^ 2 * (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
              S.scale x -
            S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) *
              (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) =
      fun y => -(S.a ^ 2 * (Real.sin (polarAngle y) * Real.cos (polarAngle y))) /
        S.scale y := by
    funext y
    simp [christoffel, neg_div]
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 =>
        -(S.a ^ 2 * (Real.sin (polarAngle y) * Real.cos (polarAngle y)))) x :=
    ((differentiableAt_const _).mul (differentiableAt_sin_cos x)).neg
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_scale S x) hx.2.1,
    SpaceTime.deriv_neg_at,
    SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y))
      (hf := differentiableAt_sin_cos x),
    deriv_sin_cos_any, deriv_scale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> field_simp [hx.2.1] <;> ring

/-- `∂_μ Γ^ν_{φφ}` for `Γ^ν_{φφ} = -a² cosh²μ sin ν cos ν/A²`. -/
lemma deriv_christoffel_thetaphiphi (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        (-(S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x)))) * S.scale x -
            (-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (Real.sin (polarAngle x) * Real.cos (polarAngle x))))) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2))) * S.scale x -
            (-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (Real.sin (polarAngle x) * Real.cos (polarAngle x))))) *
              (S.a ^ 2 * (-(2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) =
      fun y => (-(S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))))) / S.scale y := by
    funext y
    simp [christoffel]
    ring
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => -(S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))))) x :=
    ((differentiableAt_const (S.a ^ 2)).mul
      ((differentiableAt_cosh_sq x).mul (differentiableAt_sin_cos x))).neg
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_scale S x) hx.2.1,
    SpaceTime.deriv_neg_at,
    SpaceTime.deriv_mul_at (μ := μ) (f := fun _ : SpaceTime 3 => S.a ^ 2)
      (g := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y)))
      (hf := differentiableAt_const _)
      (hg := (differentiableAt_cosh_sq x).mul (differentiableAt_sin_cos x)),
    SpaceTime.deriv_const_at,
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) ^ 2)
      (g := fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y))
      (hf := differentiableAt_cosh_sq x) (hg := differentiableAt_sin_cos x),
    deriv_cosh_sq_any, deriv_sin_cos_any, deriv_scale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> field_simp [hx.2.1] <;> ring

/-- `∂_μ Γ^μ_{νν}` for `Γ^μ_{νν} = -a² f(μ) sinh μ cosh μ`. -/
lemma deriv_christoffel_rthetatheta (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      -(S.a ^ 2 *
          (deriv S.metricFn (radialCoord x) *
              (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) +
            S.metricFn (radialCoord x) *
              (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2))) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) =
      fun y => -(S.a ^ 2 * S.metricFn (radialCoord y) *
        (Real.sinh (radialCoord y) * Real.cosh (radialCoord y))) := by
    funext y
    simp [christoffel]
    ring
  have hf : DifferentiableAt ℝ (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    hd.self_of_nhds.comp x (differentiableAt_coord (Sum.inr 0) x)
  have hf' : ∂_ μ (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x =
      deriv S.metricFn (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
    simpa [radialCoord] using
      SpaceTime.deriv_comp_coord S.metricFn _ (Sum.inr 0) x hd.self_of_nhds.hasDerivAt μ
  have hAf : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * S.metricFn (radialCoord y)) x :=
    (differentiableAt_const (S.a ^ 2)).mul hf
  rw [hfun, SpaceTime.deriv_neg_at,
    SpaceTime.deriv_mul_at (μ := μ)
      (f := fun y : SpaceTime 3 => S.a ^ 2 * S.metricFn (radialCoord y))
      (g := fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y))
      (hf := hAf) (hg := differentiableAt_sinh_cosh x),
    SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2) (f := fun y : SpaceTime 3 =>
      S.metricFn (radialCoord y)) hf, deriv_sinh_cosh_any, hf']
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> ring

/-- `∂_μ Γ^μ_{φφ}` for `Γ^μ_{φφ} = -a² f(μ) sinh μ cosh μ sin²ν`. -/
lemma deriv_christoffel_rphiphi (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        -(S.a ^ 2 * (deriv S.metricFn (radialCoord x) *
              (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2) +
            S.metricFn (radialCoord x) *
              ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
                Real.sin (polarAngle x) ^ 2)))
       else if μ = Sum.inr 1 then
        -(S.a ^ 2 * (S.metricFn (radialCoord x) *
            (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))))
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) =
      fun y => -(S.a ^ 2 * (S.metricFn (radialCoord y) *
        (Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
          Real.sin (polarAngle y) ^ 2))) := by
    funext y
    simp [christoffel]
    ring
  have hf : DifferentiableAt ℝ (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    hd.self_of_nhds.comp x (differentiableAt_coord (Sum.inr 0) x)
  have hinner : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
        Real.sin (polarAngle y) ^ 2) x :=
    (differentiableAt_sinh_cosh x).mul
      ((Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2)
  have hf' : ∂_ μ (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x =
      deriv S.metricFn (radialCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
    simpa [radialCoord] using
      SpaceTime.deriv_comp_coord S.metricFn _ (Sum.inr 0) x hd.self_of_nhds.hasDerivAt μ
  rw [hfun, SpaceTime.deriv_neg_at,
    SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => S.metricFn (radialCoord y) *
        (Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
          Real.sin (polarAngle y) ^ 2)) (hf := hf.mul hinner),
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 => S.metricFn (radialCoord y))
      (g := fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
        Real.sin (polarAngle y) ^ 2) (hf := hf) (hg := hinner),
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 =>
      Real.sinh (radialCoord y) * Real.cosh (radialCoord y))
      (g := fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2)
      (hf := differentiableAt_sinh_cosh x)
      (hg := (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2),
    deriv_sinh_cosh_any, deriv_sin_sq_any, hf']
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> ring

/-- `∂_μ Γ^φ_{φμ}` for `Γ^φ_{φμ} = a² sinh μ cosh μ sin²ν/B²`. -/
lemma deriv_christoffel_phiphir (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              Real.sin (polarAngle x) ^ 2) * S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
          (S.axialScale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          (S.axialScale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
        Real.sin (polarAngle y) ^ 2) / S.axialScale y := by
    funext y
    simp [christoffel]
    ring
  have hinner : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
        Real.sin (polarAngle y) ^ 2) x :=
    (differentiableAt_sinh_cosh x).mul
      ((Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2)
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * (Real.sinh (radialCoord y) *
        Real.cosh (radialCoord y) * Real.sin (polarAngle y) ^ 2)) x :=
    (differentiableAt_const _).mul hinner
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_axialScale S x) hx.2.2,
    SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) * Real.cosh (radialCoord y) *
        Real.sin (polarAngle y) ^ 2) (hf := hinner),
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 =>
      Real.sinh (radialCoord y) * Real.cosh (radialCoord y))
      (g := fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2)
      (hf := differentiableAt_sinh_cosh x)
      (hg := (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)).pow 2),
    deriv_sinh_cosh_any, deriv_sin_sq_any, deriv_axialScale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;>
    field_simp [hx.2.2] <;> ring_nf

/-- `∂_μ Γ^φ_{φν}` for `Γ^φ_{φν} = a² cosh²μ sin ν cos ν/B²`. -/
lemma deriv_christoffel_phiphitheta (S : HyperbolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) * S.axialScale x -
            S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
          (S.axialScale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
            S.axialScale x -
            S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
              (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          (S.axialScale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) =
      fun y => S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))) / S.axialScale y := by
    funext y
    simp [christoffel]
    ring
  have hinner : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))) x :=
    (differentiableAt_cosh_sq x).mul (differentiableAt_sin_cos x)
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y)))) x :=
    (differentiableAt_const _).mul hinner
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_axialScale S x) hx.2.2,
    SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))) (hf := hinner),
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) ^ 2)
      (g := fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y))
      (hf := differentiableAt_cosh_sq x) (hg := differentiableAt_sin_cos x),
    deriv_cosh_sq_any, deriv_sin_cos_any, deriv_axialScale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;>
    field_simp [hx.2.2] <;> ring_nf

/-- The index order `Γ^t_{μt}` of the trace differentiates as `Γ^t_{tμ}`, so the closed form of
`deriv_christoffel_ttr` applies to it. -/
lemma deriv_christoffel_ttr_symm (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inr 0) (Sum.inl i)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inl i) (Sum.inr 0)) x := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inl i) (Sum.inr 0)
      (Sum.inl i)))]

lemma deriv_christoffel_thetather_symm (S : HyperbolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              S.scale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
            (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0)))]
  exact deriv_christoffel_thetather S x hx hcont hd μ

lemma deriv_christoffel_phiphir_symm (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              Real.sin (polarAngle x) ^ 2) * S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
          (S.axialScale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          (S.axialScale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0)))]
  exact deriv_christoffel_phiphir S x hx hcont hd μ

/-- The index order `Γ^φ_{φν}` of the trace is the order `Γ^φ_{νφ}` recorded in
`deriv_christoffel_phiphitheta`. -/
lemma deriv_christoffel_phiphitheta_symm (S : HyperbolicMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2) (Sum.inr 2)
      (Sum.inr 1)))]

end HyperbolicMetric

end Metrics.Hyperbolic

end GeneralRelativity
