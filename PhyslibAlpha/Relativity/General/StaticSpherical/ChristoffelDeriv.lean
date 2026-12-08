/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.StaticSpherical.Christoffel
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp

/-!

# Derivatives of the static spherical Christoffel symbols

The partial derivatives `∂_r Γ^k_{ij}` and `∂_θ Γ^k_{ij}` that the Riemann components contain.

## i. Overview

The Riemann tensor of a coordinate metric is built from the Christoffel symbols and their
coordinate derivatives, so the curvature of a static spherically symmetric spacetime needs
`∂_μ Γ^k_{ij}`. Each symbol of `StaticSpherical/Christoffel.lean` is a function of the radial
coordinate, or of the polar angle alone, and this module differentiates them: on a neighbourhood of
a regular point the computed Christoffel symbols agree with their closed-form values
(`eventual_christoffel_*`), and the chain rules `deriv_comp_radius` and `deriv_comp_polar` turn the
spacetime derivative into the ordinary derivative of the profile. `Γ^r_{φφ}` depends on both
coordinates and uses the product rule.

## ii. Key results

- `StaticSphericalMetric.eventually_regular` : regularity of the chart persists on a neighbourhood,
  and `StaticSphericalMetric.eventual_christoffel_eq` the agreement of the whole table there.
- `StaticSphericalMetric.eventual_christoffel_*` : each computed symbol agrees with its profile
  near a regular point.
- `StaticSphericalMetric.deriv_comp_radius`, `_polar` : the chain rules `∂_μ (ψ ∘ r) = ψ' δ_{μr}`
  and `∂_μ (ψ ∘ θ) = ψ' δ_{μθ}`.
- `StaticSphericalMetric.deriv_christoffel_*` : the radial derivatives `∂_r` of the seven symbols
  with a radial profile and the polar derivatives `∂_θ` of `Γ^θ_{φφ}` and `Γ^φ_{θφ}`, together
  with the mixed radial-polar derivative `∂_μ Γ^r_{φφ}`.

## iii. Table of contents

- A. Regularity and the Christoffel table on a neighbourhood
- B. Derivatives of the Christoffel symbols

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=66). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace StaticSpherical

namespace StaticSphericalMetric

/-!

## A. Regularity and the Christoffel table on a neighbourhood

A regular point has a whole neighbourhood of regular points, because the three conditions defining
`regular` are the nonvanishing of continuous functions. On that neighbourhood the computed symbols
agree with the closed-form table of `StaticSpherical/Christoffel.lean`, which is what the derivative
lemmas of section B differentiate.

-/

/-- The chart of regular points is open: regularity persists on a neighbourhood. -/
lemma eventually_regular (S : StaticSphericalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x)) :
    ∀ᶠ y in nhds x, y ∈ S.regular := by
  have hr : ContinuousAt (fun y : SpaceTime 3 => radius y) x :=
    (differentiable_radius x).continuousAt
  have hp : ContinuousAt (fun y : SpaceTime 3 => polar y) x :=
    (differentiable_polar x).continuousAt
  filter_upwards [hr.eventually_ne hx.1, (hcont.comp hr).eventually_ne hx.2.1,
    (Real.continuous_sin.continuousAt.comp hp).eventually_ne hx.2.2] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Neighbourhood equality between the computed Christoffel symbols and the closed-form table,
around any regular point at which the radial metric function is differentiable on a neighbourhood.
-/
lemma eventual_christoffel_eq (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s) (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => S.toCoordinateMetric.christoffel y k i j)
      =ᶠ[nhds x] fun y => S.christoffelComp y k i j := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiable_radius x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_eq S y hy hydiff hy.2.1 k i j

/-!

## B. Derivatives of the Christoffel symbols

Each symbol is replaced by its closed-form profile on a neighbourhood, and the chain rule then
gives the derivative in terms of `f`, `f'` and `f''` through the derivative of the profile.

-/

/-- Near a regular point, `Γ^t_{tr}` is the profile `f'/(2f)`. -/
lemma eventual_christoffel_ttr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0))
      =ᶠ[nhds x] fun y => deriv S.metricFn (radius y) / (2 * S.metricFn (radius y)) := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiable_radius x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_ttr S y hy hydiff

/-- Near a regular point, `Γ^r_{tt}` is the profile `f f'/2`. -/
lemma eventual_christoffel_rtt (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0))
      =ᶠ[nhds x] fun y => S.metricFn (radius y) * deriv S.metricFn (radius y) / 2 := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiable_radius x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_rtt S y hy hydiff

/-- Near a regular point, `Γ^r_{rr}` is the profile `-f'/(2f)`. -/
lemma eventual_christoffel_rrr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0))
      =ᶠ[nhds x] fun y => -(deriv S.metricFn (radius y)) / (2 * S.metricFn (radius y)) := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiable_radius x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_rrr S y hy hydiff

/-- The radial derivative of `Γ^t_{tr}` is the derivative of its profile `f'/(2f)`. -/
lemma deriv_christoffel_ttr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_ttr S x hx hcont hd)]
  rw [deriv_comp_radius (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) x
    (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 0)]
  simp

/-- The radial derivative of `Γ^r_{tt}` is the derivative of its profile `f f'/2`. -/
lemma deriv_christoffel_rtt (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_rtt S x hx hcont hd)]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
      (radius x) :=
    ((hf.mul hf').div_const 2)
  rw [deriv_comp_radius (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) x hψ (Sum.inr 0)]
  simp

/-- The radial derivative of `Γ^r_{rr}` is the derivative of its profile `-f'/(2f)`. -/
lemma deriv_christoffel_rrr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_rrr S x hx hcont hd)]
  rw [deriv_comp_radius (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) x
    (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) (Sum.inr 0)]
  simp

/-- Chain rule for a profile of the polar angle: `∂_μ (ψ ∘ θ) = ψ'(θ)` in the polar slot and zero
otherwise. -/
lemma deriv_comp_polar (ψ : ℝ → ℝ) (x : SpaceTime 3)
    (hψ : DifferentiableAt ℝ ψ (polar x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => ψ (polar y)) x = deriv ψ (polar x) * (if μ = Sum.inr 1 then 1 else 0) := by
  have h : (fun y : SpaceTime 3 => ψ (polar y)) = fun y => ψ (y (Sum.inr 1)) := rfl
  rw [h]
  exact deriv_comp_coord ψ (deriv ψ (polar x)) (Sum.inr 1) x hψ.hasDerivAt μ

/-- Near a regular point, `Γ^r_{θθ}` is the profile `-r f`. -/
lemma eventual_christoffel_rthetatheta (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1))
      =ᶠ[nhds x] fun y => -(radius y * S.metricFn (radius y)) := by
  filter_upwards [eventually_regular S hx hcont] with y hy
  exact christoffel_rthetatheta S y hy

/-- Near a regular point, `Γ^r_{φφ}` is the profile `-r f sin²θ`. -/
lemma eventual_christoffel_rphiphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2))
      =ᶠ[nhds x] fun y => -(radius y * S.metricFn (radius y)) * Real.sin (polar y) ^ 2 := by
  filter_upwards [eventually_regular S hx hcont] with y hy
  have h := christoffel_rphiphi S y
  have h' : S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)
      = -(radius y * S.metricFn (radius y) * Real.sin (polar y) ^ 2) := h
  rw [h']
  ring

/-- Near a regular point, `Γ^θ_{rθ}` is the profile `1/r`. -/
lemma eventual_christoffel_thetathetar (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1))
      =ᶠ[nhds x] fun y => 1 / radius y := by
  filter_upwards [eventually_regular S hx hcont] with y hy
  exact christoffel_thetathetar S y hy

/-- Near a regular point, `Γ^θ_{φφ}` is the profile `-sin θ cos θ`. -/
lemma eventual_christoffel_thetaphiphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2))
      =ᶠ[nhds x] fun y => -(Real.sin (polar y) * Real.cos (polar y)) := by
  filter_upwards [eventually_regular S hx hcont] with y hy
  exact christoffel_thetaphiphi S y hy

/-- Near a regular point, `Γ^φ_{rφ}` is the profile `1/r`. -/
lemma eventual_christoffel_phiphir (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2))
      =ᶠ[nhds x] fun y => 1 / radius y := by
  filter_upwards [eventually_regular S hx hcont] with y hy
  exact christoffel_phiphir S y hy

/-- Near a regular point, `Γ^φ_{θφ}` is the profile `cos θ / sin θ`. -/
lemma eventual_christoffel_phiphitheta (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2))
      =ᶠ[nhds x] fun y => Real.cos (polar y) / Real.sin (polar y) := by
  filter_upwards [eventually_regular S hx hcont] with y hy
  exact christoffel_phiphitheta S y hy

/-- Radial derivative of `Γ^r_{θθ}`, from the profile `-r f`. -/
lemma deriv_christoffel_rthetatheta (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      deriv (fun s : ℝ => -(s * S.metricFn s)) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_rthetatheta S x hx hcont)]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => -(s * S.metricFn s)) (radius x) :=
    (differentiableAt_id.mul hf).neg
  rw [deriv_comp_radius (fun s : ℝ => -(s * S.metricFn s)) x hψ (Sum.inr 0)]
  simp

/-- Radial derivative of `Γ^θ_{rθ}`, from the profile `1/r`. -/
lemma deriv_christoffel_thetathetar (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) x =
      deriv (fun s : ℝ => 1 / s) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_thetathetar S x hx hcont)]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => 1 / s) (radius x) :=
    differentiableAt_const 1 |>.div differentiableAt_id hx.1
  rw [deriv_comp_radius (fun s : ℝ => 1 / s) x hψ (Sum.inr 0)]
  simp

/-- Radial derivative of `Γ^φ_{rφ}`, from the profile `1/r`. -/
lemma deriv_christoffel_phiphir (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      deriv (fun s : ℝ => 1 / s) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_phiphir S x hx hcont)]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => 1 / s) (radius x) :=
    differentiableAt_const 1 |>.div differentiableAt_id hx.1
  rw [deriv_comp_radius (fun s : ℝ => 1 / s) x hψ (Sum.inr 0)]
  simp

/-- Polar derivative of `Γ^θ_{φφ}`, from the profile `-sin θ cos θ`. -/
lemma deriv_christoffel_thetaphiphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    ∂_ (Sum.inr 1) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) x =
      deriv (fun s : ℝ => -(Real.sin s * Real.cos s)) (polar x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_thetaphiphi S x hx hcont)]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => -(Real.sin s * Real.cos s)) (polar x) :=
    ((Real.differentiableAt_sin.mul Real.differentiableAt_cos)).neg
  rw [deriv_comp_polar (fun s : ℝ => -(Real.sin s * Real.cos s)) x hψ (Sum.inr 1)]
  simp

/-- Polar derivative of `Γ^φ_{θφ}`, from the profile `cos θ / sin θ`. -/
lemma deriv_christoffel_phiphitheta (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x)) :
    ∂_ (Sum.inr 1) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      deriv (fun s : ℝ => Real.cos s / Real.sin s) (polar x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_phiphitheta S x hx hcont)]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => Real.cos s / Real.sin s) (polar x) :=
    Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2
  rw [deriv_comp_polar (fun s : ℝ => Real.cos s / Real.sin s) x hψ (Sum.inr 1)]
  simp

/-- Derivative of `Γ^r_{φφ}`, from the profile `-r f sin²θ`: radial and polar parts. -/
lemma deriv_christoffel_rphiphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      deriv (fun s : ℝ => -(s * S.metricFn s)) (radius x) * Real.sin (polar x) ^ 2 *
          (if μ = Sum.inr 0 then 1 else 0) +
        -(radius x * S.metricFn (radius x)) *
          deriv (fun s : ℝ => Real.sin s ^ 2) (polar x) * (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_rphiphi S x hx hcont)]
  rw [SpaceTime.deriv_mul_at μ
    (f := fun y => -(radius y * S.metricFn (radius y)))
    (g := fun y => Real.sin (polar y) ^ 2)
    ((differentiable_radius x).mul (hf.comp x (differentiable_radius x)) |>.neg)
    (differentiable_sin_polar_sq x)]
  rw [deriv_comp_radius (fun s : ℝ => -(s * S.metricFn s)) x
      ((differentiableAt_id.mul hf).neg) μ,
    deriv_comp_polar (fun s : ℝ => Real.sin s ^ 2) x
      ((Real.differentiableAt_sin.pow 2)) μ]
  ring

end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity
