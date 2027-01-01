/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Tables

/-!

# Ricci curvature of the static spherical metric

The Ricci tensor and the Ricci scalar of `ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`, computed from the
Christoffel table and its derivatives.

## i. Overview

The Ricci tensor is the trace `Ric_{σν} = ∑ ρ, R^ρ_{σρν}` of the coordinate Riemann tensor, so each
component combines two derivatives of the connection with a contraction of connection products. For
a static spherically symmetric metric the connection is the table `christoffel`: its `t`- and
`φ`-derivatives vanish, and its `r`- and `θ`-derivatives are the profiles differentiated in
`Metrics/Spherical/ChristoffelDeriv.lean`.

This module computes the four diagonal components, the ones entering the field equations of the
Schwarzschild, Kottler and Reissner–Nordström spacetimes: `Ric_{tt}` and `Ric_{rr}` carry the
second derivative of `f`, while `Ric_{θθ}` and `Ric_{φφ}` depend on `f` and `f'` alone. Contracting
them against the inverse metric gives the Ricci scalar, which is the trace of the field equations.

The twelve remaining components vanish. The chart is diagonal, so every symbol that could reach the
trace is differentiated in a direction in which it is constant, and the products that survive are
indexed by two different directions.

A trace differentiates every symbol, including the fifty-five that vanish, and it writes the lower
indices in the order the trace produces. Section A therefore identifies a symbol by its profile
alone, so that the components below name only the derivatives they use, and each component then
reduces to an identity in `f`, `f'`, `f''`, `r` and `sin θ` that `field_simp` and `ring` close.

## ii. Key results

- `Metrics.Spherical.ricci_tt` : `Ric_{tt} = f (r f'' + 2 f') / (2 r)`.
- `Metrics.Spherical.ricci_rr` : `Ric_{rr} = -(r f'' + 2 f') / (2 r f)`.
- `Metrics.Spherical.ricci_thetatheta` : `Ric_{θθ} = 1 - f - r f'`.
- `Metrics.Spherical.ricci_phiphi` : `Ric_{φφ} = (1 - f - r f') sin²θ`.
- `Metrics.Spherical.ricciComp_eq_zero_of_ne` : `Ric_{σν} = 0` for `σ ≠ ν`.
- `Metrics.Spherical.ricciScalar_eq` : `R = (-r² f'' - 4 r f' - 2 f + 2) / r²`.

## iii. Table of contents

- A. Derivatives of a symbol identified by its profile
- B. The diagonal components
- C. The off-diagonal components
- D. The Ricci scalar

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

## A. Derivatives of a symbol identified by its profile

`Metrics/Spherical/ChristoffelDeriv.lean` differentiates the seven symbols whose profile is
tabulated there, in the index order in which the Christoffel symbols are read off the metric. A
Ricci trace instead differentiates every symbol of the table, including the vanishing ones, and it
produces the lower indices in the order `(σ, ρ)` of the trace. These three lemmas cover that: each
receives the profile of the symbol and returns its derivative, so the component proofs below can
identify a term by its value.

-/

/-- A symbol that vanishes everywhere has vanishing coordinate derivatives, so it contributes
nothing to a curvature trace. -/
lemma deriv_christoffel_of_zero (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j μ : Fin 1 ⊕ Fin 3) (h : ∀ y : SpaceTime 3, christoffel S y k i j = 0) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y k i j) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun _ => 0 := by
    funext y
    exact h y
  rw [hc, SpaceTime.deriv_const_apply]

/-- The derivative of a symbol whose profile depends on the radius alone is `ψ'(r)` in the radial
direction and vanishes in the other three, whichever index order the symbol is written in. -/
lemma deriv_christoffel_comp_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) (ψ : ℝ → ℝ)
    (h : ∀ y : SpaceTime 3, christoffel S y k i j = ψ (radius y))
    (hψ : DifferentiableAt ℝ ψ (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y k i j) x =
      deriv ψ (radius x) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun y => ψ (radius y) := by
    funext y
    exact h y
  rw [hc, deriv_comp_radius ψ x hψ μ]

/-- The derivative of a symbol whose profile depends on the polar angle alone is `ψ'(θ)` in the
polar direction and vanishes in the other three. -/
lemma deriv_christoffel_comp_polar (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) (ψ : ℝ → ℝ)
    (h : ∀ y : SpaceTime 3, christoffel S y k i j = ψ (polar y))
    (hψ : DifferentiableAt ℝ ψ (polar x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y k i j) x =
      deriv ψ (polar x) * (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun y => ψ (polar y) := by
    funext y
    exact h y
  rw [hc, deriv_comp_polar ψ x hψ μ]

/-- The radial derivative of a symbol whose profile is `1/r`, such as `Γ^θ_{rθ}` and `Γ^θ_{θr}`,
in whichever order its lower indices are written. -/
lemma deriv_christoffel_one_div_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) (h : ∀ y : SpaceTime 3, christoffel S y k i j = 1 / radius y) :
    ∂_ (Sum.inr 0) (fun y => (toCoordinateMetric S).christoffel y k i j) x =
      deriv (fun s : ℝ => 1 / s) (radius x) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun y => 1 / radius y := by
    funext y
    exact h y
  rw [hc, deriv_comp_radius (fun s : ℝ => 1 / s) x
    (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 0)]
  simp

/-- The polar derivative of a symbol whose profile is `cos θ / sin θ`, such as `Γ^φ_{θφ}` and
`Γ^φ_{φθ}`, in whichever order its lower indices are written. -/
lemma deriv_christoffel_cot (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3)
    (h : ∀ y : SpaceTime 3, christoffel S y k i j = Real.cos (polar y) / Real.sin (polar y)) :
    ∂_ (Sum.inr 1) (fun y => (toCoordinateMetric S).christoffel y k i j) x =
      deriv (fun s : ℝ => Real.cos s / Real.sin s) (polar x) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
    (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) =
      fun y => Real.cos (polar y) / Real.sin (polar y) := by
    funext y
    exact h y
  rw [hc, deriv_comp_polar (fun s : ℝ => Real.cos s / Real.sin s) x
    (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 1)]
  simp

/-- A symbol whose profile is `f'/(2f)` depends on the radius alone, so its derivative in the time,
polar and azimuthal directions vanishes. -/
lemma deriv_christoffel_ttr_ne_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    (k i j : Fin 1 ⊕ Fin 3)
    (h : ∀ y : SpaceTime 3,
      christoffel S y k i j = deriv S.metricFn (radius y) / (2 * S.metricFn (radius y)))
    (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y k i j) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) =
      fun y => deriv S.metricFn (radius y) / (2 * S.metricFn (radius y)) := by
    funext y
    exact h y
  rw [hc, deriv_comp_radius (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s)) x
    (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) μ]
  simp [hμ]

/-- A symbol whose profile is `1/r` depends on the radius alone, so its derivative in the time,
  polar
and azimuthal directions vanishes. -/
lemma deriv_christoffel_one_div_radius_ne_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) (h : ∀ y : SpaceTime 3, christoffel S y k i j = 1 / radius y)
    (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y k i j) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) = fun y => 1 / radius y := by
    funext y
    exact h y
  rw [hc, deriv_comp_radius (fun s : ℝ => 1 / s) x
    (differentiableAt_const 1 |>.div differentiableAt_id hx.1) μ]
  simp [hμ]

/-- A symbol whose profile is `cot θ` depends on the polar angle alone, so its derivative in the
time, radial and azimuthal directions vanishes. -/
lemma deriv_christoffel_cot_ne_polar (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3)
    (h : ∀ y : SpaceTime 3, christoffel S y k i j = Real.cos (polar y) / Real.sin (polar y))
    (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y k i j) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => christoffel S y k i j) =
      fun y => Real.cos (polar y) / Real.sin (polar y) := by
    funext y
    exact h y
  rw [hc, deriv_comp_polar (fun s : ℝ => Real.cos s / Real.sin s) x
    (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) μ]
  simp [hμ]

/-- The radial symbol `Γ^r_{rr}` depends on the radius alone, so its derivative in the other three
directions vanishes. -/
lemma deriv_christoffel_rrr_ne_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y => (toCoordinateMetric S).christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)) x =
      0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (eventual_christoffel_rrr S x hx hcont hd)]
  rw [deriv_comp_radius (fun s : ℝ => -(deriv S.metricFn s) / (2 * S.metricFn s)) x
    (hf'.neg.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0)) μ]
  simp [hμ]

/-!

## B. The diagonal components

Each component is the trace of the Riemann tensor over one index of each pair, so the four terms of
the sum over `ρ` collapse to the two or three whose symbol does not vanish. Every surviving term is
a radial or polar derivative of a tabulated symbol, and the vanishing ones are removed by
`deriv_christoffel_of_zero`, which leaves an identity in the profile that `field_simp` and `ring`
close.

-/

/-- The time-time component, `Ric_{tt} = f (r f'' + 2 f') / (2 r)`. It carries the second derivative
of the metric function, and is the component the time-time field equation sets to zero. -/
lemma ricci_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inl 0) (Sum.inl 0) =
      S.metricFn (radius x) *
        (radius x * deriv (deriv S.metricFn) (radius x) + 2 * deriv S.metricFn (radius x)) /
        (2 * radius x) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_rtt S x hx hcont hd hf hf',
    Metrics.deriv_metricFn_mul_derivFn_div_two S.metricFn (radius x) hf hf']
  simp only [christoffel_eq S x hx hf hf0]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)
      (by intro y; simp [christoffel])]
  simp only [Fin.isValue, sub_self, christoffel, reduceIte, reduceCtorEq, and_false, and_true,
    or_self, mul_zero, and_self, or_false, Sum.inr.injEq, one_ne_zero, add_zero, Fin.reduceEq,
    sub_zero, zero_ne_one, or_true, zero_sub, one_div, zero_add]
  field_simp [hx.1, hf0]
  ring

/-- The radial component, `Ric_{rr} = -(r f'' + 2 f') / (2 r f)`. It is `-1/f²` times the time-time
component, the ratio fixed by `g_tt g_rr = -1`. -/
lemma ricci_rr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 0) (Sum.inr 0) =
      -(radius x * deriv (deriv S.metricFn) (radius x) + 2 * deriv S.metricFn (radius x)) /
        (2 * radius x * S.metricFn (radius x)) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_rrr S x hx hcont hd hf hf0 hf',
    Metrics.deriv_neg_derivFn_div_two_mul S.metricFn (radius x) hf hf' hf0,
    deriv_christoffel_ttr S x hx hcont hd hf hf0 hf',
    Metrics.deriv_derivFn_div_two_mul S.metricFn (radius x) hf hf' hf0,
    deriv_christoffel_one_div_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
      (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2)
      (by intro y; simp [christoffel])]
  simp only [Fin.isValue, sub_self, christoffel, reduceIte, reduceCtorEq, and_false, and_true,
    or_self, mul_zero, and_self, or_false, Sum.inr.injEq, one_ne_zero, add_zero, Fin.reduceEq,
    sub_zero, zero_ne_one, or_true, zero_sub, one_div, zero_add, _root_.deriv_inv]
  field_simp [hx.1, hf0]
  ring

/-- The polar component, `Ric_{θθ} = 1 - f - r f'`. Unlike the time and radial components it
involves no second derivative, which is why the vacuum equations fix `f` from `f'` alone. -/
lemma ricci_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 1) (Sum.inr 1) =
      1 - S.metricFn (radius x) - radius x * deriv S.metricFn (radius x) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_rthetatheta S x hx hcont hf,
    Metrics.deriv_neg_mul_metricFn S.metricFn (radius x) hf,
    deriv_christoffel_cot S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
      (by intro y; simp [christoffel]),
    Metrics.deriv_cot (polar x) hx.2.2]
  simp only [christoffel_eq S x hx hf hf0]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
      (by intro y; simp [christoffel])]
  simp only [Fin.isValue, sub_self, christoffel, reduceIte, reduceCtorEq, and_false, and_true,
    or_self, mul_zero, and_self, or_false, Sum.inr.injEq, one_ne_zero, add_zero, Fin.reduceEq,
    sub_zero, zero_ne_one, or_true, zero_sub, one_div, zero_add]
  field_simp [hx.1, hx.2.2, hf0]
  rw [show Real.cos (polar x) ^ 2 = 1 - Real.sin (polar x) ^ 2 from by
    linarith [Real.sin_sq_add_cos_sq (polar x)]]
  ring

/-- The azimuthal component, `Ric_{φφ} = (1 - f - r f') sin²θ`: the polar component scaled by the
azimuthal scale `sin²θ` of the chart. -/
lemma ricci_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 2) (Sum.inr 2) =
      (1 - S.metricFn (radius x) - radius x * deriv S.metricFn (radius x)) *
        Real.sin (polar x) ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 0),
    Metrics.deriv_neg_mul_metricFn S.metricFn (radius x) hf,
    deriv_christoffel_thetaphiphi S x hx hcont,
    Metrics.deriv_neg_sin_mul_cos (polar x)]
  simp only [christoffel_eq S x hx hf hf0]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)
      (by intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 2)
      (by intro y; simp [christoffel])]
  simp only [Fin.isValue, sub_self, christoffel, reduceIte, reduceCtorEq, and_false, and_true,
    or_self, mul_zero, and_self, or_false, Sum.inr.injEq, one_ne_zero, add_zero, Fin.reduceEq,
    sub_zero, zero_ne_one, or_true, zero_sub, one_div, zero_add]
  field_simp [hx.1, hx.2.2, hf0]
  rw [show Real.cos (polar x) ^ 2 = 1 - Real.sin (polar x) ^ 2 from by
    linarith [Real.sin_sq_add_cos_sq (polar x)]]
  ring

/-!

## C. The off-diagonal components

The chart is diagonal, so `Ric_{σν}` vanishes for `σ ≠ ν`. Every symbol that could reach the
trace is constant in the direction of the partial derivative that hits it: a symbol with a
radial profile is differentiated in time or in an angle, and one with a polar profile in the
radius. The surviving products are indexed by two different directions, so they vanish too.

`ricciComp_eq_zero_of_ne` is the public statement. Its twelve ordered pairs are proved as
file-local lemmas, one per pair, so that each case stays short and readable.

-/

private lemma ricci_tr_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inl 0) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_ttr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
    (fun y => by simp [christoffel]) (Sum.inl 0) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (by
      intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_ttheta_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular
  S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (by
      intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_tphi_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (by
      intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_rt_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_ttr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
    (fun y => by simp [christoffel]) (Sum.inl 0) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_rrr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inl 0) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inl 0) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inl 0) (by simp)]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_rtheta_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular
  S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_ttr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inr 1) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_rrr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inr 1) (by simp),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inr 1) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inr 1) (by simp)]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_rphi_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_ttr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inr 2) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_rrr_ne_radius S x hx hcont hd hf hf0 hf' (Sum.inr 2) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inr 2) (by simp),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
      (fun y => by simp [christoffel]) (Sum.inr 2) (by simp)]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_thetat_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular
  S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 1) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inl 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_cot_ne_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) (fun y => by
      simp [christoffel]) (Sum.inl 0) (by simp)]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_thetar_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular
  S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 1) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)
      (fun y => by simp [christoffel]) (Sum.inr 1) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_cot_ne_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) (fun y => by
      simp [christoffel]) (Sum.inr 0) (by simp)]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]
  ring

private lemma ricci_thetaphi_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈
  regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_cot_ne_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) (fun y => by
      simp [christoffel]) (Sum.inr 2) (by simp)]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_phit_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inl 0) (by
      intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_phir_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_one_div_radius_ne_radius S x hx hcont hd (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)
      (fun y => by simp [christoffel]) (Sum.inr 2) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) (by
      intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

private lemma ricci_phitheta_eq_zero (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈
  regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (by
    intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (by
      intro y; simp [christoffel]),
    deriv_christoffel_cot_ne_polar S x hx hcont hd (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (fun y => by
      simp [christoffel]) (Sum.inr 2) (by simp),
    deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) (by
      intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf hf0]
  simp [christoffel]

/-- Every off-diagonal Ricci component vanishes: `Ric_{σν} = 0` for distinct indices `σ` and `ν`.
The chart is diagonal, so each symbol the trace reaches is either identically zero or constant in
the direction its partial derivative uses. -/
lemma ricciComp_eq_zero_of_ne (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric S).ricciComp x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν
  · exact False.elim (absurd rfl hσν)
  · exact ricci_tr_eq_zero S x hx hcont hd hf hf0 hf'
  · exact ricci_ttheta_eq_zero S x hx hcont hd hf hf0
  · exact ricci_tphi_eq_zero S x hx hcont hd hf hf0
  · exact ricci_rt_eq_zero S x hx hcont hd hf hf0 hf'
  · exact False.elim (absurd rfl hσν)
  · exact ricci_rtheta_eq_zero S x hx hcont hd hf hf0 hf'
  · exact ricci_rphi_eq_zero S x hx hcont hd hf hf0 hf'
  · exact ricci_thetat_eq_zero S x hx hcont hd hf hf0
  · exact ricci_thetar_eq_zero S x hx hcont hd hf hf0
  · exact False.elim (absurd rfl hσν)
  · exact ricci_thetaphi_eq_zero S x hx hcont hd hf hf0
  · exact ricci_phit_eq_zero S x hx hcont hd hf hf0
  · exact ricci_phir_eq_zero S x hx hcont hd hf hf0
  · exact ricci_phitheta_eq_zero S x hx hcont hd hf hf0
  · exact False.elim (absurd rfl hσν)

/-!

## D. The Ricci scalar

Contracting the diagonal Ricci tensor against the diagonal inverse metric leaves the single sum
`∑ σ, g^{σσ} Ric_{σσ}`, that is `-(1/f) Ric_{tt} + f Ric_{rr} + r⁻² Ric_{θθ} + r⁻² sin⁻²θ Ric_{φφ}`.
The `sin²θ` of `Ric_{φφ}` cancels the `sin⁻²θ` of the inverse metric, so the scalar depends on the
radius alone.

-/

/-- The Ricci scalar `R = (-r² f'' - 4 r f' - 2 f + 2) / r²`, the trace of the field equations. -/
lemma ricciScalar_eq (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).ricciScalar x =
      (-((radius x) ^ 2) * deriv (deriv S.metricFn) (radius x) -
          4 * radius x * deriv S.metricFn (radius x) - 2 * S.metricFn (radius x) + 2) /
        (radius x) ^ 2 := by
  rw [CoordinateMetric.ricciScalar_eq_diag (toCoordinateMetric S) x (fun k l hkl => by
    simp [hkl])]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    toCoordinateMetric_ginvComp, ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi]
  rw [ricci_tt S x hx hcont hd hf hf0 hf', ricci_rr S x hx hcont hd hf hf0 hf',
    ricci_thetatheta S x hx hcont hd hf hf0, ricci_phiphi S x hx hcont hd hf hf0]
  field_simp [hx.1, hx.2.2, hf0]
  ring

end Metrics.Spherical

end GeneralRelativity
