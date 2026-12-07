/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.StaticSpherical.ChristoffelTable
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Riemann curvature of the static spherical metric: the `(t, r)` sector

Two components of the coordinate Riemann tensor of a static spherically symmetric metric, computed
from the Christoffel table and its derivatives.

## i. Overview

The coordinate Riemann tensor is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`, so each
component combines two derivatives of the connection with a contraction of connection products.
For a static spherically symmetric metric the connection is the table `christoffelComp` and its
`t`-derivatives vanish, while the `r`-derivatives are the ones computed in
`StaticSpherical/ChristoffelDeriv.lean`.

This module proves the two components that carry the second radial derivative of the metric
function, `R^t_{rtr}` and `R^r_{ttr}`, and evaluates them in closed form in terms of `f`, `f'` and
`f''`. Together with the angular components they determine the Ricci tensor of any metric of the
form `ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`, and hence the vacuum condition `f'' = 0`-type
equations of Schwarzschild, Kottler and Reissner–Nordström spacetimes.

The proof rewrites the two derivative terms: the `t`-derivative of a table entry vanishes
(`SpaceTime.deriv_congr_nhds` with `eventual_christoffel_eq` followed by `simp`), and the
`r`-derivative is the profile derivative of `StaticSpherical/ChristoffelDeriv.lean`, differentiated
once more with `HasDerivAt.div`. The contraction is expanded with `Fintype.sum_sum_type` after the
computed symbols are replaced by the table.

## ii. Key results

- `StaticSphericalMetric.riemann_ttrtr` : `R^t_{rtr} = -f''/(2f)`.
- `StaticSphericalMetric.riemann_rttr` : `R^r_{ttr} = -d(f f'/2)/dr + f'²/2`.

## iii. Table of contents

- A. The component `R^t_{rtr}`
- B. The component `R^r_{ttr}`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=83). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace StaticSpherical

namespace StaticSphericalMetric

/-!

## A. The component `R^t_{rtr}`

With `ρ = t`, `σ = r`, `μ = t` and `ν = r`, the first derivative term vanishes because the metric
does not depend on `t`, and the connection products contribute `-2 (f'/(2f))²`.

-/

/-- `R^t_{rtr} = -f''/(2f)` for a static spherically symmetric metric. -/
lemma riemann_ttrtr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (deriv S.metricFn) (radius x)) / (2 * S.metricFn (radius x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffelComp]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radius x) :=
    deriv_christoffel_ttr S x hx hcont hd hf hf0 hf'
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffelComp, Fintype.sum_sum_type]
  have hderiv : deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radius x) =
      (deriv (deriv S.metricFn) (radius x) * (2 * S.metricFn (radius x)) -
        deriv S.metricFn (radius x) * (2 * deriv S.metricFn (radius x))) /
        (2 * S.metricFn (radius x)) ^ 2 :=
    (hf'.hasDerivAt.div (hf.hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hf0)).deriv
  rw [hderiv]
  field_simp [hf0]
  ring

/-!

## B. The component `R^r_{ttr}`

With `ρ = r`, `σ = t`, `μ = t` and `ν = r`, the derivative term is `-d(f f'/2)/dr` and the
connection products contribute `f'²/2`.

-/

/-- `R^r_{ttr} = -d(f f'/2)/dr + f'²/2` for a static spherically symmetric metric. -/
lemma riemann_rttr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radius x)) +
        (deriv S.metricFn (radius x)) ^ 2 / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffelComp]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radius x) :=
    deriv_christoffel_rtt S x hx hcont hd hf hf'
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffelComp, Fintype.sum_sum_type]
  field_simp [hf0]
  ring

end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity
