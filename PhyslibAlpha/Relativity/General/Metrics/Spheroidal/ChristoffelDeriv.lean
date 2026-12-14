/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.ChristoffelTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Derivatives of the spheroidal Christoffel symbols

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
the elementary factors `sinh ξ cosh ξ` and `sin η cos η`.

## ii. Key results

- `SpheroidalMetric.deriv_christoffel_ttr`, `deriv_christoffel_rtt`, `deriv_christoffel_rrr` :
  `∂_ξ` of the three static symbols.
- `SpheroidalMetric.deriv_christoffel_time` : the derivative along `t` of any symbol, which
  vanishes because no closed form depends on `t`.
- `SpheroidalMetric.deriv_christoffel_thetather_symm`, `deriv_christoffel_phiphir_symm` : the same
  derivative in the order of the lower index pair that the curvature formula produces.
- `SpheroidalMetric.deriv_christoffel_thetather`, `deriv_christoffel_thetathetatheta`,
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

namespace Metrics.Spheroidal

-- The script of section C closes the two direction cases with different tactics, so the linters
-- report the branches that do not apply to a particular direction.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SpheroidalMetric

/-!

## A. The static pair along the radial coordinate

-/

/-- `∂_μ Γ^t_{tξ} = d/dξ (f'/(2f)) [μ = ξ]`, in every direction `μ`. -/
lemma deriv_christoffel_ttr_any (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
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
lemma deriv_christoffel_ttr (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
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

/-- `∂_μ Γ^ξ_{tt} = d/dξ (f f'/2) [μ = ξ]`, in every direction `μ`. -/
lemma deriv_christoffel_rtt_any (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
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
lemma deriv_christoffel_rtt (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hd : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl i) (Sum.inl i)) x =
      (deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2 := by
  rw [deriv_christoffel_rtt_any S x i hf hf' hd (Sum.inr 0)]
  simp

/-- `∂_μ Γ^ξ_{ξξ} = d/dξ (-f'/(2f)) [μ = ξ]`, in every direction `μ`. -/
lemma deriv_christoffel_rrr_any (S : SpheroidalMetric) (x : SpaceTime 3)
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
lemma deriv_christoffel_rrr (S : SpheroidalMetric) (x : SpaceTime 3)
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

No closed form of the spheroidal Christoffel symbols depends on `t`, so every symbol has vanishing
derivative along the time direction.

-/

/-- The derivative of a spheroidal Christoffel symbol along `t` vanishes. -/
lemma deriv_christoffel_time (S : SpheroidalMetric) (x : SpaceTime 3) (j : Fin 1)
    (k i m : Fin 1 ⊕ Fin 3)
    (h : ∀ᶠ y in nhds x, S.toCoordinateMetric.christoffel y k i m =
      S.toCoordinateMetric.christoffel x k i m) :
    ∂_ (Sum.inl j) (fun y => S.toCoordinateMetric.christoffel y k i m) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inl j) h, SpaceTime.deriv_const_at]

/-!

## C. The angular symbols along both coordinates

The differentiability of the two scales and of the elementary products lives with the chart
coordinates, in `Spheroidal/Derivatives.lean`; what is left here is the derivatives of those
products and then the seven symbols themselves.

-/

/-- `∂_μ (sinh ξ cosh ξ) = (cosh²ξ + sinh²ξ) [μ = ξ]`. -/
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

/-- `∂_μ (sin η cos η) = (cos²η - sin²η) [μ = η]`. -/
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

/-- `∂_μ Γ^η_{ξη}` for `Γ^η_{ξη} = a² sinh ξ cosh ξ/A²`. -/
lemma deriv_christoffel_thetather (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              S.scale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (-(S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x))) *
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

/-- `∂_μ Γ^η_{ηη}` for `Γ^η_{ηη} = a² sin η cos η/A²`. -/
lemma deriv_christoffel_thetathetatheta (S : SpheroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        (-(S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2) *
              S.scale x -
            S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) *
              (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) =
      fun y => S.a ^ 2 * (Real.sin (polarAngle y) * Real.cos (polarAngle y)) /
        S.scale y := by
    funext y
    simp [christoffel]
    ring
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 =>
        S.a ^ 2 * (Real.sin (polarAngle y) * Real.cos (polarAngle y))) x :=
    (differentiableAt_const _).mul (differentiableAt_sin_cos x)
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_scale S x) hx.2.1,
    SpaceTime.deriv_const_mul_at μ (S.a ^ 2) (differentiableAt_sin_cos x),
    deriv_sin_cos_any, deriv_scale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> field_simp [hx.2.1] <;> ring

/-- `∂_μ Γ^ξ_{ηη}` for `Γ^ξ_{ηη} = -a² f sinh ξ cosh ξ`. -/
lemma deriv_christoffel_rthetatheta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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

/-- `∂_μ Γ^η_{φφ}` for `Γ^η_{φφ} = -a² sinh²ξ sin η cos η/A²`. -/
lemma deriv_christoffel_thetaphiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        (-(S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x)))) * S.scale x -
            (-(S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
                (Real.sin (polarAngle x) * Real.cos (polarAngle x))))) *
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (-(S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2))) * S.scale x -
            (-(S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
                (Real.sin (polarAngle x) * Real.cos (polarAngle x))))) *
              (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) =
      fun y => (-(S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))))) / S.scale y := by
    funext y
    simp [christoffel]
    ring
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => -(S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))))) x :=
    ((differentiableAt_const (S.a ^ 2)).mul
      (((Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).mul
        (differentiableAt_sin_cos x))).neg
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_scale S x) hx.2.1,
    SpaceTime.deriv_neg_at,
    SpaceTime.deriv_mul_at (μ := μ) (f := fun _ : SpaceTime 3 => S.a ^ 2)
      (g := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y)))
      (hf := differentiableAt_const _)
      (hg := ((Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).mul
        (differentiableAt_sin_cos x)),
    SpaceTime.deriv_const_at,
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 =>
      Real.sinh (radialCoord y) ^ 2)
      (g := fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y))
      (hf := (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2)
      (hg := differentiableAt_sin_cos x),
    deriv_sinh_sq, deriv_sin_cos_any, deriv_scale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> field_simp [hx.2.1] <;> ring

/-- `∂_μ Γ^φ_{φξ}` for `Γ^φ_{φξ} = a² sinh ξ cosh ξ sin²η/B²`. -/
lemma deriv_christoffel_phiphir (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
          (S.axialScale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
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
    deriv_sinh_cosh_any, deriv_sin_sq, deriv_axialScale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;>
    field_simp [hx.2.2] <;> ring_nf

/-- `∂_μ Γ^ξ_{φφ}` for `Γ^ξ_{φφ} = -a² f sinh ξ cosh ξ sin²η`. -/
lemma deriv_christoffel_rphiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
    deriv_sinh_cosh_any, deriv_sin_sq, hf']
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;> ring

/-- `∂_μ Γ^φ_{φη}` for `Γ^φ_{φη} = a² sinh²ξ sin η cos η/B²`. -/
lemma deriv_christoffel_phiphitheta (S : SpheroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) * S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
          (S.axialScale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
            S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
              (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
                (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          (S.axialScale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) =
      fun y => S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))) / S.axialScale y := by
    funext y
    simp [christoffel]
    ring
  have hinner : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))) x :=
    ((Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2).mul
      (differentiableAt_sin_cos x)
  have hnum : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => S.a ^ 2 * (Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y)))) x :=
    (differentiableAt_const _).mul hinner
  rw [hfun, SpaceTime.deriv_div_at μ hnum (differentiableAt_axialScale S x) hx.2.2,
    SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
      (f := fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2 *
        (Real.sin (polarAngle y) * Real.cos (polarAngle y))) (hf := hinner),
    SpaceTime.deriv_mul_at (μ := μ) (f := fun y : SpaceTime 3 =>
      Real.sinh (radialCoord y) ^ 2)
      (g := fun y : SpaceTime 3 => Real.sin (polarAngle y) * Real.cos (polarAngle y))
      (hf := (Real.differentiableAt_sinh.comp x (differentiableAt_coord (Sum.inr 0) x)).pow 2)
      (hg := differentiableAt_sin_cos x),
    deriv_sinh_sq, deriv_sin_cos_any, deriv_axialScale_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;>
    field_simp [hx.2.2] <;> ring_nf

/-- The index order `Γ^t_{ξt}` of the trace differentiates as `Γ^t_{tξ}`, so the closed form of
`deriv_christoffel_ttr_any` applies to it. -/
lemma deriv_christoffel_ttr_symm (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inr 0) (Sum.inl i)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl i) (Sum.inl i) (Sum.inr 0)) x := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inl i) (Sum.inr 0)
      (Sum.inl i)))]

/-- The index order `Γ^φ_{φη}` of the trace differentiates as the order `Γ^φ_{ηφ}` recorded in
`deriv_christoffel_phiphitheta`. -/
lemma deriv_christoffel_phiphitheta_symm (S : SpheroidalMetric) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)) x =
      ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2) (Sum.inr 2)
      (Sum.inr 1)))]

lemma deriv_christoffel_thetather_symm (S : SpheroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)) x =
      (if μ = Sum.inr 0 then
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              S.scale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)))) /
          (S.scale x) ^ 2
       else if μ = Sum.inr 1 then
        (-(S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x))) *
            (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
          (S.scale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 0)))]
  exact deriv_christoffel_thetather S x hx hcont hd μ

lemma deriv_christoffel_phiphir_symm (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
          (S.axialScale x) ^ 2
       else if μ = Sum.inr 1 then
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
                (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          (S.axialScale x) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2)
      (Sum.inr 2) (Sum.inr 0)))]
  exact deriv_christoffel_phiphir S x hx hcont hd μ

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
