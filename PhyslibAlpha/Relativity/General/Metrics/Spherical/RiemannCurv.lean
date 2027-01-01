/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Tables

/-!

# Riemann curvature of the static spherical metric

Eighteen components of the coordinate Riemann tensor of a static spherically symmetric metric,
computed from the Christoffel table and its derivatives.

## i. Overview

The coordinate Riemann tensor is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`, so each
component combines two derivatives of the connection with a contraction of connection products.
For a static spherically symmetric metric the connection is the table `christoffel` and its
`t`-derivatives vanish, while the `r`-derivatives are the ones computed in
`Metrics/Spherical/ChristoffelDeriv.lean`.

This module proves the independent components of the coordinate Riemann tensor of such a metric
and evaluates them in closed form in terms of `f`, `f'` and `f''`. Sections A to G give the seven
components that enter the Ricci tensor of any metric of the form
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`, and hence the vacuum equations of the Schwarzschild,
Kottler and Reissner–Nordström spacetimes. Sections H to R give the remaining eleven, which are the
same six classes with the first index and the index pair exchanged; a component whose first index
is `t` or `r` carries an extra factor of the metric, so `R^t_{θtθ} = -r f'/2` while the
metric-paired `R^θ_{ttθ}` is `-f f'/(2r)`.

The proof rewrites the two derivative terms: the `t`-derivative of a table entry vanishes
(`SpaceTime.deriv_eq_of_eventuallyEq` with `eventual_christoffel_eq` followed by `simp`), and the
`r`-derivative is the profile derivative of `Metrics/Spherical/ChristoffelDeriv.lean`,
differentiated once more with `HasDerivAt.div`. The contraction is expanded with
`Fintype.sum_sum_type` after the computed symbols are replaced by the table.

## ii. Key results

- `Metrics.Spherical.riemann_tr_tr` : `R^t_{rtr} = -f''/(2f)`.
- `Metrics.Spherical.riemann_rt_tr` : `R^r_{ttr} = -d(f f'/2)/dr + f'²/2`.
- `Metrics.Spherical.riemann_rtheta_thetar` : `R^r_{θθr} = r f'/2`.
- `Metrics.Spherical.riemann_rphi_phir` : `R^r_{φφr} = r f' sin²θ / 2`.
- `Metrics.Spherical.riemann_thetat_ttheta` : `R^θ_{ttθ} = -f f'/(2r)`.
- `Metrics.Spherical.riemann_phit_tphi` : `R^φ_{ttφ} = -f f'/(2r)`.
- `Metrics.Spherical.riemann_thetaphi_thetaphi` : `R^θ_{φθφ} = (1 - f) sin²θ`.
- `Metrics.Spherical.riemann_ttheta_ttheta` : `R^t_{θtθ} = -r f'/2`.
- `Metrics.Spherical.riemann_tphi_tphi` : `R^t_{φtφ} = -r f' sin²θ / 2`.
- `Metrics.Spherical.riemann_thetar_thetar` : `R^θ_{rθr} = -f'/(2rf)`.
- `Metrics.Spherical.riemann_phir_phir` : `R^φ_{rφr} = -f'/(2rf)`.
- `Metrics.Spherical.riemann_phitheta_phitheta` : `R^φ_{θφθ} = 1 - f`, with its twin
  `riemann_thetaphi_phitheta` giving `R^θ_{φφθ} = (f - 1) sin²θ`.

## iii. Table of contents

- A. The component `R^t_{rtr}`
- B. The component `R^r_{ttr}`
- C. The component `R^r_{θθr}`
- D. The component `R^r_{φφr}`
- E. The component `R^θ_{ttθ}`
- F. The component `R^φ_{ttφ}`
- G. The component `R^θ_{φθφ}`
- H. The component `R^t_{θtθ}`
- I. The component `R^t_{θθt}`
- J. The component `R^t_{φtφ}`
- K. The component `R^t_{φφt}`
- L. The component `R^θ_{rθr}`
- M. The component `R^θ_{rrθ}`
- N. The component `R^φ_{rφr}`
- O. The component `R^φ_{rrφ}`
- P. The component `R^φ_{θφθ}`
- Q. The component `R^φ_{θθφ}`
- R. The component `R^θ_{φφθ}`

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

namespace Metrics.Spherical

/-!

## A. The component `R^t_{rtr}`

With `ρ = t`, `σ = r`, `μ = t` and `ν = r`, the first derivative term vanishes because the metric
does not depend on `t`, and the connection products contribute `-2 (f'/(2f))²`.

-/

/-- `R^t_{rtr} = -f''/(2f)` for a static spherically symmetric metric. -/
lemma riemann_tr_tr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (deriv S.metricFn) (radius x)) / (2 * S.metricFn (radius x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      deriv (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) (radius x) :=
    deriv_christoffel_ttr S x hx hcont hd hf hf0 hf'
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel, Fintype.sum_sum_type]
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
lemma riemann_rt_tr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radius x)) +
        (deriv S.metricFn (radius x)) ^ 2 / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      deriv (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2) (radius x) :=
    deriv_christoffel_rtt S x hx hcont hd hf hf'
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel, Fintype.sum_sum_type]
  field_simp [hf0]
  ring

/-!

## C. The component `R^r_{θθr}`

With `ρ = r`, `σ = θ`, `μ = θ` and `ν = r`, the `θ`-derivative term vanishes and the remaining
`r`-derivative of `Γ^r_{θθ} = -r f` together with the connection products give `r f'/2`.

-/

/-- `R^r_{θθr} = r f'/2` for a static spherically symmetric metric. -/
lemma riemann_rtheta_thetar (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) =
      radius x * deriv S.metricFn (radius x) / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)) x =
      deriv (fun s : ℝ => -(s * S.metricFn s)) (radius x) :=
    deriv_christoffel_rthetatheta S x hx hcont hf
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel, Fintype.sum_sum_type]
  have hd' : deriv (fun i : ℝ => i * S.metricFn i) (radius x) =
      S.metricFn (radius x) + radius x * deriv S.metricFn (radius x) := by
    have h : HasDerivAt (fun i : ℝ => i * S.metricFn i)
        (S.metricFn (radius x) + radius x * deriv S.metricFn (radius x)) (radius x) := by
      convert (hasDerivAt_id (radius x)).mul hf.hasDerivAt using 1
      · funext i
        rfl
      · have hid : ∀ a : ℝ, id a = a := fun a => rfl
        simp only [hid]
        ring
    exact h.deriv
  rw [hd']
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [↓reduceIte, Fin.isValue, Fin.succ_zero_eq_one, one_ne_zero, Fin.succ_one_eq_two,
    Fin.reduceEq, add_zero, zero_add]
  field_simp [hx.1, hf0]
  ring

/-!

## D. The component `R^r_{φφr}`

With `ρ = r`, `σ = φ`, `μ = φ` and `ν = r`, the `φ`-derivative term vanishes and the
radial derivative of `Γ^r_{φφ} = -r f sin²θ` together with the connection products give
`r f' sin²θ / 2`.

-/

lemma riemann_rphi_phir (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) =
      radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2 / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)) x =
      deriv (fun s : ℝ => -(s * S.metricFn s)) (radius x) * Real.sin (polar x) ^ 2 := by
    have h := deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 0)
    simpa using h
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [↓reduceIte, Fin.isValue, Fin.succ_zero_eq_one, one_ne_zero, Fin.succ_one_eq_two,
    Fin.reduceEq, add_zero, zero_add]
  have hd' : deriv (fun i : ℝ => i * S.metricFn i) (radius x) =
      S.metricFn (radius x) + radius x * deriv S.metricFn (radius x) := by
    have h : HasDerivAt (fun i : ℝ => i * S.metricFn i)
        (S.metricFn (radius x) + radius x * deriv S.metricFn (radius x)) (radius x) := by
      convert (hasDerivAt_id (radius x)).mul hf.hasDerivAt using 1
      · funext i
        rfl
      · have hid : ∀ a : ℝ, id a = a := fun a => rfl
        simp only [hid]
        ring
    exact h.deriv
  rw [hd']
  field_simp [hx.1, hx.2.2, hf0]
  ring

/-!

## E. The component `R^θ_{ttθ}`

With `ρ = θ`, `σ = t`, `μ = t` and `ν = θ`, both derivative terms vanish by staticity and
the connection products give `-f f'/(2r)`.

-/

lemma riemann_thetat_ttheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) =
      -(S.metricFn (radius x) * deriv S.metricFn (radius x)) / (2 * radius x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 1) (Sum.inr 1) (Sum.inl 0))
        = fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0))
        = fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hf0]

/-!

## F. The component `R^φ_{ttφ}`

With `ρ = φ`, `σ = t`, `μ = t` and `ν = φ`, the same computation as the `θ` component,
with the `φ` connection `1/r`, gives `-f f'/(2r)`.

-/

lemma riemann_phit_tphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) =
      -(S.metricFn (radius x) * deriv S.metricFn (radius x)) / (2 * radius x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 2) (Sum.inr 2) (Sum.inl 0))
        = fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 2) (Sum.inl 0) (Sum.inl 0))
        = fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hf0]

/-!

## G. The component `R^θ_{φθφ}`

With `ρ = θ`, `σ = φ`, `μ = θ` and `ν = φ`, the polar derivative of `Γ^θ_{φφ}` and the
connection products combine to `(1 - f) sin²θ`.

-/

lemma riemann_thetaphi_thetaphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      (1 - S.metricFn (radius x)) * Real.sin (polar x) ^ 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)) x =
      deriv (fun s : ℝ => -(Real.sin s * Real.cos s)) (polar x) :=
    deriv_christoffel_thetaphiphi S x hx hcont
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 1) (Sum.inr 1) (Sum.inr 2))
        = fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hx.2.2, hf0]
  ring

/-!

## H. The component `R^t_{θtθ}`

With `ρ = t`, `σ = θ`, `μ = t` and `ν = θ`, both derivative terms vanish and the single
surviving product `Γ^t_{tr} Γ^r_{θθ}` gives `-r f'/2`.

-/

/-- `R^t_{θtθ} = -r f'/2` for a static spherically symmetric metric. -/
lemma riemann_ttheta_ttheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      -(radius x * deriv S.metricFn (radius x)) / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h_a : ∂_ (Sum.inl 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h_b : ∂_ (Sum.inr 1) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  rw [h_a, h_b]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hf0]

/-!

## I. The component `R^t_{θθt}`

Antisymmetry in the last pair turns `R^t_{θtθ} = -r f'/2` into `R^t_{θθt} = r f'/2`.

-/

/-- `R^t_{θθt} = r f'/2` for a static spherically symmetric metric. -/
lemma riemann_ttheta_thetat (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) =
      radius x * deriv S.metricFn (radius x) / 2 := by
  rw [CoordinateMetric.riemannComp_skew_last, riemann_ttheta_ttheta S x hx hcont hd hf hf0]
  ring

/-!

## J. The component `R^t_{φtφ}`

With `ρ = t`, `σ = φ`, `μ = t` and `ν = φ`, the same product as `R^t_{θtθ}` picks up the
`sin²θ` of the `φ` direction and gives `-r f' sin²θ/2`.

-/

/-- `R^t_{φtφ} = -r f' sin²θ/2` for a static spherically symmetric metric. -/
lemma riemann_tphi_tphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      -(radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2) / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h_a : ∂_ (Sum.inl 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h_b : ∂_ (Sum.inr 2) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  rw [h_a, h_b]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hf0]

/-!

## K. The component `R^t_{φφt}`

Antisymmetry in the last pair turns `R^t_{φtφ} = -r f' sin²θ/2` into `r f' sin²θ/2`.

-/

/-- `R^t_{φφt} = r f' sin²θ/2` for a static spherically symmetric metric. -/
lemma riemann_tphi_phit (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) =
      radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2 / 2 := by
  rw [CoordinateMetric.riemannComp_skew_last, riemann_tphi_tphi S x hx hcont hd hf hf0]
  ring

/-!

## L. The component `R^θ_{rθr}`

With `ρ = θ`, `σ = r`, `μ = θ` and `ν = r`, the polar derivative vanishes and the radial
derivative of `Γ^θ_{θr} = 1/r` cancels against `Γ^θ_{rθ} Γ^θ_{θr}`, leaving `-f'/(2rf)`.

-/

/-- `R^θ_{rθr} = -f'/(2rf)` for a static spherically symmetric metric. -/
lemma riemann_thetar_thetar (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
      -(deriv S.metricFn (radius x)) / (2 * radius x * S.metricFn (radius x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h_a : ∂_ (Sum.inr 1) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h_b : ∂_ (Sum.inr 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)) x =
      deriv (fun s : ℝ => 1 / s) (radius x) := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)) =
        fun y => 1 / radius y := by
      funext y
      simp [christoffel]
    rw [hc, deriv_comp_radius (fun s : ℝ => 1 / s) x
      (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 0)]
    simp
  rw [h_a, h_b]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hf0]
  ring

/-!

## M. The component `R^θ_{rrθ}`

Antisymmetry in the last pair turns `R^θ_{rθr} = -f'/(2rf)` into `f'/(2rf)`.

-/

/-- `R^θ_{rrθ} = f'/(2rf)` for a static spherically symmetric metric. -/
lemma riemann_thetar_rtheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) =
      (deriv S.metricFn (radius x)) / (2 * radius x * S.metricFn (radius x)) := by
  rw [CoordinateMetric.riemannComp_skew_last, riemann_thetar_thetar S x hx hcont hd hf hf0]
  ring

/-!

## N. The component `R^φ_{rφr}`

With `ρ = φ`, `σ = r`, `μ = φ` and `ν = r`, the same cancellation as `R^θ_{rθr}` gives
`-f'/(2rf)`.

-/

/-- `R^φ_{rφr} = -f'/(2rf)` for a static spherically symmetric metric. -/
lemma riemann_phir_phir (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
      -(deriv S.metricFn (radius x)) / (2 * radius x * S.metricFn (radius x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h_a : ∂_ (Sum.inr 2) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h_b : ∂_ (Sum.inr 0) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)) x =
      deriv (fun s : ℝ => 1 / s) (radius x) := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)) =
        fun y => 1 / radius y := by
      funext y
      simp [christoffel]
    rw [hc, deriv_comp_radius (fun s : ℝ => 1 / s) x
      (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 0)]
    simp
  rw [h_a, h_b]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hf0]
  ring

/-!

## O. The component `R^φ_{rrφ}`

Antisymmetry in the last pair turns `R^φ_{rφr} = -f'/(2rf)` into `f'/(2rf)`.

-/

/-- `R^φ_{rrφ} = f'/(2rf)` for a static spherically symmetric metric. -/
lemma riemann_phir_rphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) =
      (deriv S.metricFn (radius x)) / (2 * radius x * S.metricFn (radius x)) := by
  rw [CoordinateMetric.riemannComp_skew_last, riemann_phir_phir S x hx hcont hd hf hf0]
  ring

/-!

## P. The component `R^φ_{θφθ}`

With `ρ = φ`, `σ = θ`, `μ = φ` and `ν = θ`, the azimuthal derivative vanishes, the polar
derivative of `Γ^φ_{φθ} = cot θ` and the product `Γ^φ_{φr} Γ^r_{θθ} = -f` combine to `1 - f`.

-/

/-- `R^φ_{θφθ} = 1 - f` for a static spherically symmetric metric. -/
lemma riemann_phitheta_phitheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
      1 - S.metricFn (radius x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h_a : ∂_ (Sum.inr 2) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)) =
        fun _ => 0 := by
      funext y
      simp [christoffel]
    rw [hc, SpaceTime.deriv_const_apply]
  have h_b : ∂_ (Sum.inr 1) (fun y =>
      (toCoordinateMetric S).christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)) x =
      deriv (fun s : ℝ => Real.cos s / Real.sin s) (polar x) := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    have hc : (fun y : SpaceTime 3 => christoffel S y (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)) =
        fun y => Real.cos (polar y) / Real.sin (polar y) := by
      funext y
      simp [christoffel]
    rw [hc, deriv_comp_polar (fun s : ℝ => Real.cos s / Real.sin s) x
      (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 1)]
    simp
  have hcot : deriv (fun s : ℝ => Real.cos s / Real.sin s) (polar x) =
      -1 / Real.sin (polar x) ^ 2 := by
    have h : HasDerivAt (fun s : ℝ => Real.cos s / Real.sin s)
        ((-Real.sin (polar x) * Real.sin (polar x) - Real.cos (polar x) * Real.cos (polar x)) /
          Real.sin (polar x) ^ 2) (polar x) :=
      (Real.hasDerivAt_cos (polar x)).div (Real.hasDerivAt_sin (polar x)) hx.2.2
    rw [h.deriv]
    field_simp [hx.2.2]
    nlinarith [Real.sin_sq_add_cos_sq (polar x)]
  rw [h_a, h_b, hcot]
  simp only [christoffel_eq S x hx hf hf0]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hx.2.2, hf0]
  nlinarith [Real.sin_sq_add_cos_sq (polar x)]

/-!

## Q. The component `R^φ_{θθφ}`

Antisymmetry in the last pair turns `R^φ_{θφθ} = 1 - f` into `f - 1`.

-/

/-- `R^φ_{θθφ} = f - 1` for a static spherically symmetric metric. -/
lemma riemann_phitheta_thetaphi (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) =
      S.metricFn (radius x) - 1 := by
  rw [CoordinateMetric.riemannComp_skew_last, riemann_phitheta_phitheta S x hx hcont hd hf hf0]
  ring

/-!

## R. The component `R^θ_{φφθ}`

Antisymmetry in the last pair turns `R^θ_{φθφ} = (1 - f) sin²θ` into `(f - 1) sin²θ`.

-/

/-- `R^θ_{φφθ} = (f - 1) sin²θ` for a static spherically symmetric metric. -/
lemma riemann_thetaphi_phitheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) =
      (S.metricFn (radius x) - 1) * Real.sin (polar x) ^ 2 := by
  rw [CoordinateMetric.riemannComp_skew_last, riemann_thetaphi_thetaphi S x hx hcont hd hf hf0]
  ring

end Metrics.Spherical

end GeneralRelativity
