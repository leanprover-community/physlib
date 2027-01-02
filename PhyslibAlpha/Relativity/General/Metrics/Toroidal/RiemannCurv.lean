/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.ChristoffelDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Riemann curvature of the static toroidal metric

The independent Riemann components of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² +
a² sinh²ξ D⁻² dφ²` with `D = cosh ξ - cos η`, in closed form.

## i. Overview

The coordinate Riemann tensor is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`, so each
component combines two derivatives of the connection with a contraction of connection products. The
computed symbols are replaced by the closed-form table (`christoffel_eq`), and the one derivative
term that does not vanish is read off from `Toroidal/ChristoffelDeriv.lean`.

The chart is static, so the connection has no time derivatives and every symbol with a lower time
index and an upper angular index vanishes. That leaves:

* `R^t_{ξtξ} = -f''/(2f)` and `R^ξ_{tξt} = f f''/2`, the pair the chart shares with every static
  diagonal metric;
* `R^η_{tηt} = -f f' sinh ξ/(2D)` and `R^φ_{tφt} = f f'(1 - cosh ξ cos η)/(2 sinh ξ D)`, the pieces
  `-Γ^η_{ηξ} Γ^ξ_{tt}` and `-Γ^φ_{φξ} Γ^ξ_{tt}` of the diagonal formula;
* `R^t_{ηtη} = a² f' sinh ξ/(2D³)` and `R^t_{φtφ} = -a² f' sinh ξ(1 - cosh ξ cos η)/(2D³)`, the
  pieces `Γ^t_{tξ} Γ^ξ_{ηη}` and `Γ^t_{tξ} Γ^ξ_{φφ}`.

Together they are the mixed components with one time index whose symbol derivatives are either zero
or, for `Γ^t_{tξ}` and `Γ^ξ_{tt}`, derivatives of a profile in `ξ` alone.

The components with two spatial curvature indices, treated in section D, pair `ξ`, `η` and `φ`.
Each combines the derivatives of two symbols that depend on both chart coordinates, read off from
`Toroidal/ChristoffelDeriv.lean`, with products of the connection. The `ηφ` component collapses to a
single product because the two derivative terms cancel against the connection products.

## ii. Key results

- `ToroidalMetric.riemann_txitxi` : `R^t_{ξtξ} = -f''/(2f)`.
- `ToroidalMetric.riemann_xitxit` : `R^ξ_{tξt} = f f''/2`.
- `ToroidalMetric.riemann_tetateta` : `R^t_{ηtη} = a² f' sinh ξ/(2D³)`.
- `ToroidalMetric.riemann_etatetat` : `R^η_{tηt} = -f f' sinh ξ/(2D)`.
- `ToroidalMetric.riemann_tphitphi` : `R^t_{φtφ} = -a² f' sinh ξ(1 - cosh ξ cos η)/(2D³)`.
- `ToroidalMetric.riemann_phitphit` : `R^φ_{tφt} = f f'(1 - cosh ξ cos η)/(2 sinh ξ D)`.
- `ToroidalMetric.riemann_xietaxieta` : `R^ξ_{ηξη} = a²(f' D sinh ξ/2 + f(1 - cosh ξ cos η -
  sinh²ξ))/D⁴`.
- `ToroidalMetric.riemann_xiphixiphi` : `R^ξ_{φξφ} = a²(f sinh²ξ(2 - cosh ξ cos η - cos²η) -
  f' D sinh ξ(1 - cosh ξ cos η)/2)/D⁴`.
- `ToroidalMetric.riemann_etaphietaphi` : `R^η_{φηφ} = sinh²ξ(1 - cosh ξ cos η)(a²f -
  D²)/D⁴`.
- `ToroidalMetric.riemann_xiphietaphi` : `R^ξ_{φηφ} = a²f sinh ξ sin η(1 - cosh ξ cos η)/D⁴`.

## iii. Table of contents

- A. The components `R^t_{ξtξ}` and `R^ξ_{tξt}`
- B. The components `R^t_{ηtη}` and `R^η_{tηt}`
- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`
- D. The components with two spatial indices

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

-- The branches of `repeat first` below are tried on every goal of a component, and the

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The components `R^t_{ξtξ}` and `R^ξ_{tξt}`

With `ρ = t`, `σ = ξ`, `μ = t` and `ν = ξ`, the `t`-derivative of `Γ^t_{ξξ} = 0` vanishes, the
`ξ`-derivative of `Γ^t_{tξ}` is the derivative of `f'/(2f)`, and the connection products contribute
`-2 (f'/(2f))²`.

-/

/-- `R^t_{ξtξ} = -f''/(2f)` for the static toroidal metric. -/
lemma riemann_txitxi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (deriv S.metricFn) (xiCoord x)) / (2 * S.metricFn (xiCoord x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (xiCoord x) :=
    deriv_christoffel_ttxi S x hx hcont hd hf hf'
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  simp [christoffel, Fintype.sum_sum_type]
  have hderiv : deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (xiCoord x) =
      (deriv (deriv S.metricFn) (xiCoord x) * (2 * S.metricFn (xiCoord x)) -
        deriv S.metricFn (xiCoord x) * (2 * deriv S.metricFn (xiCoord x))) /
        (2 * S.metricFn (xiCoord x)) ^ 2 :=
    GeneralRelativity.Metrics.deriv_derivFn_div_two_mul S.metricFn (xiCoord x) hf hf' hx.1
  rw [hderiv]
  field_simp [hx.1]
  ring

/-- `R^ξ_{tξt} = f f''/2` for the static toroidal metric. -/
lemma riemann_xitxit (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
      S.metricFn (xiCoord x) * deriv (deriv S.metricFn) (xiCoord x) / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (xiCoord x) :=
    deriv_christoffel_xitt S x hx hcont hd hf hf'
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  have hderiv : deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s) (xiCoord x) =
      deriv S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) +
        S.metricFn (xiCoord x) * deriv (deriv S.metricFn) (xiCoord x) :=
    (hf.hasDerivAt.mul hf'.hasDerivAt).deriv
  rw [hderiv]
  field_simp [hx.1]
  ring

/-!

## B. The components `R^t_{ηtη}` and `R^η_{tηt}`

With `ρ = η`, `σ = t`, `μ = t` and `ν = η`, both derivative terms vanish and the only surviving
product is `-Γ^η_{ηξ} Γ^ξ_{tt}`.

-/

/-- `R^η_{tηt} = -f f' sinh ξ/(2D)` for the static toroidal metric. -/
lemma riemann_etatetat (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
      -(S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) *
          Real.sinh (xiCoord x) /
        (2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx]

/-- `R^t_{ηtη} = a² f' sinh ξ/(2D³)` for the static toroidal metric. -/
lemma riemann_tetateta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      S.a ^ 2 * deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) /
        (2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx]

/-!

## C. The components `R^t_{φtφ}` and `R^φ_{tφt}`

With `ρ = φ`, `σ = t`, `μ = t` and `ν = φ`, both derivative terms vanish and the only surviving
product is `-Γ^φ_{φξ} Γ^ξ_{tt}`.

-/

/-- `R^φ_{tφt} = f f'(1 - cosh ξ cos η)/(2 sinh ξ D)` for the static toroidal metric. -/
lemma riemann_phitphit (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
      S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (2 * Real.sinh (xiCoord x) *
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [sinh_ne_zero S hx, conformal_ne_zero S hx]

/-- `R^t_{φtφ} = -a² f' sinh ξ (1 - cosh ξ cos η)/(2D³)` for the static toroidal metric. -/
lemma riemann_tphitphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      -(S.a ^ 2 * deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (2 * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx]

/-!

## D. The components with two spatial indices

With `ρ = ξ`, `σ = η`, `μ = ξ` and `ν = η`, the derivatives are `∂_ξ Γ^ξ_{ηη}` and the vanishing
`∂_η Γ^ξ_{ξη}`, and the connection products contribute `Γ^ξ_{ξξ} Γ^ξ_{ηη} - Γ^ξ_{ηη} Γ^η_{ξη}`. With
`ρ = ξ`, `σ = φ` the same structure gives `∂_ξ Γ^ξ_{φφ} - Γ^ξ_{φφ} Γ^φ_{ξφ}`, and with `ρ = η`,
`σ = φ` the derivative `∂_η Γ^η_{φφ}` with the products `Γ^η_{ηξ} Γ^ξ_{φφ} - Γ^η_{φφ} Γ^φ_{ηφ}`,
whose last two terms cancel in the form `sin²η + cos²η = 1`.

-/

set_option maxHeartbeats 2000000 in
/-- `R^ξ_{ηξη}` equals `a²(f' D sinh ξ/2 + f(1 - cosh ξ cos η - sinh²ξ))` divided by `D⁴`, for
the static toroidal metric. -/
lemma riemann_xietaxieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      S.a ^ 2 * (deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
            conformal x / 2 +
          S.metricFn (xiCoord x) *
            (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x) -
              Real.sinh (xiCoord x) ^ 2)) /
        conformal x ^ 4 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_xietaeta S x hx hcont hd hf]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf
  simp (config := { failIfUnchanged := false }) only [Real.sinh_sq]; ring_nf

set_option maxHeartbeats 2000000 in
/-- `R^ξ_{φξφ}` equals `a²(f sinh²ξ(2 - cosh ξ cos η - cos²η) - f' D sinh ξ (1 - cosh ξ cos η)/2)`
divided by `D⁴`, for the static toroidal metric. -/
lemma riemann_xiphixiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      S.a ^ 2 * (S.metricFn (xiCoord x) * Real.sinh (xiCoord x) ^ 2 *
            (2 - Real.cosh (xiCoord x) * Real.cos (etaCoord x) -
              Real.cos (etaCoord x) ^ 2) -
          deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
              (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) * conformal x / 2) /
        conformal x ^ 4 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_xiphiphi S x hx hcont hd hf]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf
  simp (config := { failIfUnchanged := false }) only [Real.sinh_sq]; ring_nf

set_option maxHeartbeats 2000000 in
/-- `R^η_{φηφ}` equals `sinh²ξ (1 - cosh ξ cos η)(a²f - D²)` divided by `D⁴`, for the static
Toroidal metric. -/
lemma riemann_etaphietaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      Real.sinh (xiCoord x) ^ 2 *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) *
          (S.a ^ 2 * S.metricFn (xiCoord x) - conformal x ^ 2) /
        conformal x ^ 4 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_etaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf

set_option maxHeartbeats 2000000 in
/-- `R^ξ_{φηφ}` equals `a²f sinh ξ sin η (1 - cosh ξ cos η)` divided by `D⁴`, for the static
toroidal metric. It is the only mixed component whose two index pairs are distinct, the axial
index `φ` occurring once in each. -/
lemma riemann_xiphietaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
          Real.sin (etaCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        conformal x ^ 4 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_xiphiphi S x hx hcont hd hf]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf
  simp (config := { failIfUnchanged := false }) only [Real.sinh_sq]; ring_nf

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
