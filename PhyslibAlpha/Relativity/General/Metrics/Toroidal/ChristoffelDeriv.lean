/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import Physlib.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.ChristoffelTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Derivatives of the toroidal Christoffel symbols

The partial derivatives `∂_μ Γ^k_{ij}` of every nonvanishing toroidal symbol, in closed form and in
every coordinate direction.

## i. Overview

The Riemann, Ricci and Kretschmann curvatures are built from the connection and its coordinate
derivatives, so the chart needs `∂_μ Γ^k_{ij}` for all ten nonvanishing symbols of
`Toroidal/ChristoffelTable.lean`. A symbol is replaced on a neighbourhood by its closed-form table
entry (`eventual_christoffel_eq`), after which the derivative is a derivative of an explicit
expression in the two chart coordinates `ξ` and `η`.

Three of the ten symbols take the profile `f(ξ)` alone — `Γ^t_{tξ}`, `Γ^ξ_{tt}` and `Γ^ξ_{ξξ}` —
so their derivative is the ordinary derivative of a one-variable profile, read off through
`SpaceTime.deriv_comp_coord`. `deriv_christoffel_comp_xi` packages that for an arbitrary
profile, and `deriv_christoffel_of_zero` records that a symbol vanishing everywhere has vanishing
derivative.

The other seven mix the two coordinates through the conformal factor `D = cosh ξ - cos η`, so no
chain rule along a single coordinate reaches them. Each is written as a quotient of products of
`cosh ξ`, `sinh ξ`, `cos η`, `sin η` and `D`, and its derivative follows from the quotient, product
and chain rules of `SpaceTime.Derivatives` together with the direction-generic coordinate
derivatives of `Toroidal/Derivatives.lean`. The result is stated for an arbitrary direction `μ`,
with the `ξ`- and `η`-derivatives as the two nonzero branches, so that a curvature trace can read
every term it needs from one lemma per symbol.

## ii. Key results

- `ToroidalMetric.deriv_christoffel_of_zero`, `deriv_christoffel_comp_xi` : the derivative of a
  vanishing symbol, and of a symbol whose profile is a function of `ξ`.
- `ToroidalMetric.deriv_christoffel_ttxi`, `deriv_christoffel_xitt` : the radial derivatives of
  `Γ^t_{tξ}` and `Γ^ξ_{tt}`.
- `ToroidalMetric.deriv_christoffel_etaxieta`, `deriv_christoffel_etaetaeta`,
  `deriv_christoffel_etaphiphi` : the derivatives of `Γ^η_{ξη}`, `Γ^η_{ηη}` and `Γ^η_{φφ}`.
- `ToroidalMetric.deriv_christoffel_phixiphi`, `deriv_christoffel_phietaphi` : the derivatives of
  `Γ^φ_{ξφ}` and `Γ^φ_{ηφ}`.
- `ToroidalMetric.deriv_christoffel_xietaeta`, `deriv_christoffel_xiphiphi` : the derivatives of
  the two symbols with an upper radial index, `Γ^ξ_{ηη}` and `Γ^ξ_{φφ}`.

## iii. Table of contents

- A. Vanishing symbols and symbols with a radial profile
- B. The angular symbols
- C. The axial symbols and the two radial-index symbols

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. Vanishing symbols and symbols with a radial profile

Two shortcuts cover most of a curvature trace: a symbol that is identically zero contributes
nothing, and a symbol that is a one-variable function of `ξ` is differentiated by the ordinary
derivative of that function.

-/

/-- A symbol that vanishes everywhere has vanishing coordinate derivatives, so it contributes
nothing to a curvature trace. -/
lemma deriv_christoffel_of_zero (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (k i j μ : Fin 1 ⊕ Fin 3) (h : ∀ y : SpaceTime 3, christoffel S y k i j = 0) :
    ∂_ μ (fun y => S.toCoordinateMetric.christoffel y k i j) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun _ => 0 := by
    funext y
    exact h y
  rw [hc, SpaceTime.deriv_const_apply]

/-- The derivative of a symbol whose profile depends on the radius alone is `ψ'(ξ)` in the radial
direction and vanishes in the other three, whichever index order the symbol is written in. -/
lemma deriv_christoffel_comp_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) (ψ : ℝ → ℝ)
    (h : ∀ y : SpaceTime 3, christoffel S y k i j = ψ (xiCoord y))
    (hψ : DifferentiableAt ℝ ψ (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.toCoordinateMetric.christoffel y k i j) x =
      deriv ψ (xiCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun y => ψ (xiCoord y) := by
    funext y
    exact h y
  rw [hc]
  have hcomp := SpaceTime.deriv_comp_coord ψ (deriv ψ (xiCoord x)) (Sum.inr 0) x
    hψ.hasDerivAt μ
  simpa only [xiCoord] using hcomp

/-- The derivative of `Γ^t_{tξ} = f'/(2f)` in every direction is the derivative of its profile along
`ξ` and zero in the other three. -/
lemma deriv_christoffel_ttxi_any (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (xiCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have hψ : DifferentiableAt ℝ (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
      (xiCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn (xiCoord x)
      hf hf' hx.1).differentiableAt
  exact deriv_christoffel_comp_xi S x hx hcont hd _ _ _ _
    (fun y => by simp [christoffel]) hψ μ

/-- The derivative of `Γ^ξ_{tt} = f f'/2` in every direction is the derivative of its profile along
`ξ` and zero in the other three. -/
lemma deriv_christoffel_xitt_any (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (xiCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have hψ : DifferentiableAt ℝ (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
      (xiCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_metricFn_mul_derivFn_div_two S.metricFn
      (xiCoord x) hf hf').differentiableAt
  exact deriv_christoffel_comp_xi S x hx hcont hd _ _ _ _
    (fun y => by simp [christoffel]) hψ μ

/-- The derivative of `Γ^ξ_{ξξ} = -f'/(2f)` in every direction is the derivative of its profile
along `ξ` and zero in the other three. -/
lemma deriv_christoffel_xixixi_any (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) (xiCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have hψ : DifferentiableAt ℝ (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s))
      (xiCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_neg_derivFn_div_two_mul S.metricFn (xiCoord x)
      hf hf' hx.1).differentiableAt
  exact deriv_christoffel_comp_xi S x hx hcont hd _ _ _ _
    (fun y => by simp [christoffel]) hψ μ

/-- Two symbols with the same closed form have the same coordinate derivatives. This is how a
trace, which writes the lower indices in the order it produces them, reaches a symbol tabulated
in the opposite order. -/
lemma deriv_christoffel_congr (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    {k i j k' i' j' : Fin 1 ⊕ Fin 3} {μ : Fin 1 ⊕ Fin 3}
    (h : ∀ y : SpaceTime 3, christoffel S y k i j = christoffel S y k' i' j') :
    ∂_ μ (fun y => S.toCoordinateMetric.christoffel y k i j) x =
      ∂_ μ (fun y => S.toCoordinateMetric.christoffel y k' i' j') x := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j),
    SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k' i' j')]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) =
      fun y => christoffel S y k' i' j' := by
    funext y
    exact h y
  rw [hc]

/-- The radial derivative of `Γ^t_{tξ}` is the derivative of its profile `f'/(2f)`. -/
lemma deriv_christoffel_ttxi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (xiCoord x) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  simp only [christoffel]
  have hf0 : S.metricFn (xiCoord x) ≠ 0 := hx.1
  have hψ : DifferentiableAt ℝ (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
      (xiCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_derivFn_div_two_mul S.metricFn (xiCoord x)
      hf hf' hf0).differentiableAt
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
    (deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (xiCoord x))
    (Sum.inr 0) x hψ.hasDerivAt (Sum.inr 0)
  simpa [xiCoord] using h

/-- The radial derivative of `Γ^ξ_{tt}` is the derivative of its profile `f f'/2`. -/
lemma deriv_christoffel_xitt (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    ∂_ (Sum.inr 0) (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (xiCoord x) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  simp only [christoffel]
  have hψ : DifferentiableAt ℝ (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
      (xiCoord x) :=
    (GeneralRelativity.Metrics.hasDerivAt_metricFn_mul_derivFn_div_two S.metricFn
      (xiCoord x) hf hf').differentiableAt
  have h := SpaceTime.deriv_comp_coord (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
    (deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (xiCoord x))
    (Sum.inr 0) x hψ.hasDerivAt (Sum.inr 0)
  simpa [xiCoord] using h

/-!

## B. The angular symbols

`Γ^η_{ξη} = -sinh ξ/D`, `Γ^η_{ηη} = -sin η/D` and `Γ^η_{φφ} = sinh²ξ sin η/D` all mix the two
coordinates. Their derivatives are read off with the quotient rule, the derivative of `D` in each
direction, and the identities `cosh²ξ - sinh²ξ = 1` and `sin²η + cos²η = 1`, which are substituted
before the denominators are cleared.

-/

/-- The derivative of `Γ^η_{ξη} = -sinh ξ/D`: `(cosh ξ cos η - 1)/D²` along `ξ` and
`sinh ξ sin η/D²` along `η`. -/
lemma deriv_christoffel_etaxieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        (Real.cosh (xiCoord x) * Real.cos (etaCoord x) - 1) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else if μ = Sum.inr 1 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)) =
      fun y => -(Real.sinh (xiCoord y)) /
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) := by
    funext y
    simp [christoffel]
  have hnum : DifferentiableAt ℝ (fun y : SpaceTime 3 => -(Real.sinh (xiCoord y))) x :=
    (differentiableAt_sinh_xi (x := x)).neg
  rw [hfun, SpaceTime.deriv_div μ hnum
      (differentiableAt_conformal (x := x)) (conformal_ne_zero S hx),
    SpaceTime.deriv_neg_apply, deriv_sinh_any, deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false })
  field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx]
  simp (config := { failIfUnchanged := false }) only [Real.sinh_sq]
  ring

/-- The derivative of `Γ^η_{ηη} = -sin η/D`: `sinh ξ sin η/D²` along `ξ` and
`(1 - cosh ξ cos η)/D²` along `η`. -/
lemma deriv_christoffel_etaetaeta (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else if μ = Sum.inr 1 then
        (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)) =
      fun y => -(Real.sin (etaCoord y)) /
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) := by
    funext y
    simp [christoffel]
  have hnum : DifferentiableAt ℝ (fun y : SpaceTime 3 => -(Real.sin (etaCoord y))) x :=
    (differentiableAt_sin_eta (x := x)).neg
  rw [hfun, SpaceTime.deriv_div μ hnum
      (differentiableAt_conformal (x := x)) (conformal_ne_zero S hx),
    SpaceTime.deriv_neg_apply, deriv_sin_any, deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false })
  all_goals field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx]
  simp (config := { failIfUnchanged := false }) only [Real.sin_sq]
  ring

/-- The derivative of `Γ^η_{φφ} = sinh²ξ sin η/D`: `sinh ξ sin η(cosh²ξ + 1 - 2 cosh ξ cos η)/D²`
along `ξ` and `sinh²ξ(cosh ξ cos η - 1)/D²` along `η`. -/
lemma deriv_christoffel_etaphiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) *
            (Real.cosh (xiCoord x) ^ 2 + 1 -
              2 * Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else if μ = Sum.inr 1 then
        Real.sinh (xiCoord x) ^ 2 *
            (Real.cosh (xiCoord x) * Real.cos (etaCoord x) - 1) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) =
      fun y => Real.sinh (xiCoord y) ^ 2 * Real.sin (etaCoord y) /
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) := by
    funext y
    simp [christoffel]
  have hsinh2 := differentiableAt_sinh_sq_xi (x := x)
  have hsin' := differentiableAt_sin_eta (x := x)
  have hnum : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      Real.sinh (xiCoord y) ^ 2 * Real.sin (etaCoord y)) x := hsinh2.mul hsin'
  rw [hfun, SpaceTime.deriv_div μ hnum
      (differentiableAt_conformal (x := x)) (conformal_ne_zero S hx),
    SpaceTime.deriv_mul_apply μ hsinh2 hsin', deriv_sinh_sq_any, deriv_sin_any,
    deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false }) <;>
    field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx] <;>
    simp (config := { failIfUnchanged := false }) only [Real.sinh_sq, Real.sin_sq] <;> ring

/-!

## C. The axial symbols and the two radial-index symbols

`Γ^φ_{ξφ} = (1 - cosh ξ cos η)/(sinh ξ D)` and `Γ^φ_{ηφ} = -sin η/D` carry the axial index, and
`Γ^ξ_{ηη} = a² f sinh ξ/D³` and `Γ^ξ_{φφ} = -a² f sinh ξ(1 - cosh ξ cos η)/D³` are the two symbols
whose upper index is radial. The last two carry the profile and a cube of `D`, so their derivatives
involve `f'` and, along `ξ`, the identity `cosh²ξ - sinh²ξ = 1` once more.

-/

/-- The derivative of `Γ^φ_{ξφ} = (1 - cosh ξ cos η)/(sinh ξ D)`:
`(cosh ξ cos η - 1)/D² - 1/sinh²ξ` along `ξ` and `sinh ξ sin η/D²` along `η`. -/
lemma deriv_christoffel_phixiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        (Real.cosh (xiCoord x) * Real.cos (etaCoord x) - 1) /
            (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 -
          1 / Real.sinh (xiCoord x) ^ 2
       else if μ = Sum.inr 1 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)) =
      fun y => (1 - Real.cosh (xiCoord y) * Real.cos (etaCoord y)) /
        (Real.sinh (xiCoord y) *
          (Real.cosh (xiCoord y) - Real.cos (etaCoord y))) := by
    funext y
    simp [christoffel]
  have hcξ := differentiableAt_cosh_xi (x := x)
  have hcη := differentiableAt_cos_eta (x := x)
  have hsξ := differentiableAt_sinh_xi (x := x)
  have hcξcη := differentiableAt_cosh_mul_cos (x := x)
  have hnum := differentiableAt_one_sub_cosh_mul_cos (x := x)
  have hg : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      Real.sinh (xiCoord y) *
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y))) x :=
    hsξ.mul (differentiableAt_conformal (x := x))
  have hD := conformal_ne_zero S hx
  have hs := sinh_ne_zero S hx
  rw [hfun, SpaceTime.deriv_div μ hnum hg (mul_ne_zero hs hD),
    SpaceTime.deriv_sub μ (differentiableAt_const 1) hcξcη,
    SpaceTime.deriv_mul_apply μ hcξ hcη, deriv_cosh_any, deriv_cos_any,
    SpaceTime.deriv_const_apply, SpaceTime.deriv_mul_apply μ hsξ
      (differentiableAt_conformal (x := x)), deriv_sinh_any, deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false })
  all_goals field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx]
  all_goals simp (config := { failIfUnchanged := false }) only [Real.sinh_sq]
  all_goals ring

/-- The derivative of `Γ^φ_{ηφ} = -sin η/D`, the same function as `Γ^η_{ηη}`:
`sinh ξ sin η/D²` along `ξ` and `(1 - cosh ξ cos η)/D²` along `η`. -/
lemma deriv_christoffel_phietaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else if μ = Sum.inr 1 then
        (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)) =
      fun y => -(Real.sin (etaCoord y)) /
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) := by
    funext y
    simp [christoffel]
  have hnum : DifferentiableAt ℝ (fun y : SpaceTime 3 => -(Real.sin (etaCoord y))) x :=
    (differentiableAt_sin_eta (x := x)).neg
  rw [hfun, SpaceTime.deriv_div μ hnum
      (differentiableAt_conformal (x := x)) (conformal_ne_zero S hx),
    SpaceTime.deriv_neg_apply, deriv_sin_any, deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false })
  all_goals field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx]
  simp (config := { failIfUnchanged := false }) only [Real.sin_sq]
  ring

set_option maxHeartbeats 1000000 in
/-- The derivative of `Γ^ξ_{ηη} = a² f sinh ξ/D³`:
`a²((f' sinh ξ + f cosh ξ)D - 3 f sinh²ξ)/D⁴` along `ξ` and `-3a² f sinh ξ sin η/D⁴` along `η`. -/
lemma deriv_christoffel_xietaeta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * ((deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) +
              S.metricFn (xiCoord x) * Real.cosh (xiCoord x)) *
            (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) -
          3 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) ^ 2) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 4
       else if μ = Sum.inr 1 then
        -(3 * S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
            Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 4)
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) =
      fun y => S.a ^ 2 * S.metricFn (xiCoord y) * Real.sinh (xiCoord y) /
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 3 := by
    funext y
    simp [christoffel]
  have hF := differentiableAt_metricFn_xi S x hf
  have hA : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      S.a ^ 2 * S.metricFn (xiCoord y)) x := hF.const_mul _
  have hsξ := differentiableAt_sinh_xi (x := x)
  have hnum : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      S.a ^ 2 * S.metricFn (xiCoord y) * Real.sinh (xiCoord y)) x := hA.mul hsξ
  have hden : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 3) x :=
    (differentiableAt_conformal (x := x)).pow 3
  have hD := conformal_ne_zero S hx
  rw [hfun, SpaceTime.deriv_div μ hnum hden (pow_ne_zero 3 hD),
    SpaceTime.deriv_mul_apply μ hA hsξ, SpaceTime.deriv_const_mul μ (S.a ^ 2) hF,
    deriv_metricFn_any S x hf, deriv_sinh_any,
    SpaceTime.deriv_pow μ (differentiableAt_conformal (x := x)) 3, deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false })
  all_goals field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx]

set_option maxHeartbeats 1000000 in
/-- The derivative of `Γ^ξ_{φφ} = -a² f sinh ξ(1 - cosh ξ cos η)/D³`: the profile and the axial
factor `1 - cosh ξ cos η` both contribute to the radial derivative, and the angular derivative is
`-a² f sinh ξ sin η(cosh²ξ + 2 cosh ξ cos η - 3)/D⁴`. -/
lemma deriv_christoffel_xiphiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      (if μ = Sum.inr 0 then
        -(S.a ^ 2 * (((deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) +
                  S.metricFn (xiCoord x) * Real.cosh (xiCoord x)) *
                (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) -
              S.metricFn (xiCoord x) * Real.sinh (xiCoord x) ^ 2 *
                Real.cos (etaCoord x)) *
              (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) -
            3 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) ^ 2 *
              (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x))) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 4)
       else if μ = Sum.inr 1 then
        -(S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
            Real.sin (etaCoord x) *
            (Real.cosh (xiCoord x) ^ 2 +
              2 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) - 3) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 4)
       else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd _ _ _)]
  have hfun : (fun y : SpaceTime 3 =>
      S.christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) =
      fun y => -(S.a ^ 2 * S.metricFn (xiCoord y) * Real.sinh (xiCoord y) *
        (1 - Real.cosh (xiCoord y) * Real.cos (etaCoord y)) /
        (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 3) := by
    funext y
    simp [christoffel]
  have hF := differentiableAt_metricFn_xi S x hf
  have hA : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      S.a ^ 2 * S.metricFn (xiCoord y)) x := hF.const_mul _
  have hsξ := differentiableAt_sinh_xi (x := x)
  have hcξ := differentiableAt_cosh_xi (x := x)
  have hcη := differentiableAt_cos_eta (x := x)
  have hcξcη := differentiableAt_cosh_mul_cos (x := x)
  have hsub := differentiableAt_one_sub_cosh_mul_cos (x := x)
  have hprod : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      S.a ^ 2 * S.metricFn (xiCoord y) * Real.sinh (xiCoord y)) x := hA.mul hsξ
  have hnum : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      S.a ^ 2 * S.metricFn (xiCoord y) * Real.sinh (xiCoord y) *
        (1 - Real.cosh (xiCoord y) * Real.cos (etaCoord y))) x := hprod.mul hsub
  have hden : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (Real.cosh (xiCoord y) - Real.cos (etaCoord y)) ^ 3) x :=
    (differentiableAt_conformal (x := x)).pow 3
  have hD := conformal_ne_zero S hx
  rw [hfun, SpaceTime.deriv_neg_apply,
    SpaceTime.deriv_div μ hnum hden (pow_ne_zero 3 hD),
    SpaceTime.deriv_mul_apply μ hprod hsub,
    SpaceTime.deriv_mul_apply μ hA hsξ, SpaceTime.deriv_const_mul μ (S.a ^ 2) hF,
    deriv_metricFn_any S x hf, deriv_sinh_any,
    SpaceTime.deriv_sub μ (differentiableAt_const 1) hcξcη,
    SpaceTime.deriv_mul_apply μ hcξ hcη, deriv_cosh_any, deriv_cos_any,
    SpaceTime.deriv_const_apply,
    SpaceTime.deriv_pow μ (differentiableAt_conformal (x := x)) 3, deriv_conformal_any]
  fin_cases μ <;> simp (config := { failIfUnchanged := false })
  all_goals field_simp [conformal_ne_zero S hx, sinh_ne_zero S hx]
  all_goals simp (config := { failIfUnchanged := false }) only [Real.sinh_sq]
  all_goals ring


/-- The derivative of `Γ^t_{ξt}`, which the symmetry of the table makes equal to that of
`Γ^t_{tξ}`. -/
lemma deriv_christoffel_txit_symm (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (xiCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [deriv_christoffel_congr S x hx hcont hd
    (k := Sum.inl 0) (i := Sum.inr 0) (j := Sum.inl 0)
    (k' := Sum.inl 0) (i' := Sum.inl 0) (j' := Sum.inr 0)
    (by intro y; exact christoffel_symm_lower S y _ _ _)]
  exact deriv_christoffel_ttxi_any S x hx hcont hd hf hf' μ

/-- The derivative of `Γ^η_{ηξ}`, which the symmetry of the table makes equal to that of
`Γ^η_{ξη}`. -/
lemma deriv_christoffel_etaetaxi_symm (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)) x =
      (if μ = Sum.inr 0 then
        (Real.cosh (xiCoord x) * Real.cos (etaCoord x) - 1) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else if μ = Sum.inr 1 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [deriv_christoffel_congr S x hx hcont hd
    (k := Sum.inr 1) (i := Sum.inr 1) (j := Sum.inr 0)
    (k' := Sum.inr 1) (i' := Sum.inr 0) (j' := Sum.inr 1)
    (by intro y; exact christoffel_symm_lower S y _ _ _)]
  exact deriv_christoffel_etaxieta S x hx hcont hd μ

/-- The derivative of `Γ^φ_{φξ}`, which the symmetry of the table makes equal to that of
`Γ^φ_{ξφ}`. -/
lemma deriv_christoffel_phiphixi_symm (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)) x =
      (if μ = Sum.inr 0 then
        (Real.cosh (xiCoord x) * Real.cos (etaCoord x) - 1) /
            (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 -
          1 / Real.sinh (xiCoord x) ^ 2
       else if μ = Sum.inr 1 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [deriv_christoffel_congr S x hx hcont hd
    (k := Sum.inr 2) (i := Sum.inr 2) (j := Sum.inr 0)
    (k' := Sum.inr 2) (i' := Sum.inr 0) (j' := Sum.inr 2)
    (by intro y; exact christoffel_symm_lower S y _ _ _)]
  exact deriv_christoffel_phixiphi S x hx hcont hd μ

/-- The derivative of `Γ^φ_{φη}`, which the symmetry of the table makes equal to that of
`Γ^φ_{ηφ}`. -/
lemma deriv_christoffel_phiphieta_symm (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)) x =
      (if μ = Sum.inr 0 then
        Real.sinh (xiCoord x) * Real.sin (etaCoord x) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else if μ = Sum.inr 1 then
        (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2
       else 0) := by
  rw [deriv_christoffel_congr S x hx hcont hd
    (k := Sum.inr 2) (i := Sum.inr 2) (j := Sum.inr 1)
    (k' := Sum.inr 2) (i' := Sum.inr 1) (j' := Sum.inr 2)
    (by intro y; exact christoffel_symm_lower S y _ _ _)]
  exact deriv_christoffel_phietaphi S x hx hcont hd μ

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
