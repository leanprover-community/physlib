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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

A trace differentiates every symbol, including the fifty-five that vanish, and it writes the lower
indices in the order the trace produces. Section A therefore identifies a symbol by its profile
alone, so that the components below name only the derivatives they use, and each component then
reduces to an identity in `f`, `f'`, `f''`, `r` and `sin θ` that `field_simp` and `ring` close.

## ii. Key results

- `StaticSphericalMetric.ricci_tt` : `Ric_{tt} = f (r f'' + 2 f') / (2 r)`.
- `StaticSphericalMetric.ricci_rr` : `Ric_{rr} = -(r f'' + 2 f') / (2 r f)`.
- `StaticSphericalMetric.ricci_thetatheta` : `Ric_{θθ} = 1 - f - r f'`.
- `StaticSphericalMetric.ricci_phiphi` : `Ric_{φφ} = (1 - f - r f') sin²θ`.
- `StaticSphericalMetric.ricciScalar_eq` : `R = (-r² f'' - 4 r f' - 2 f + 2) / r²`.

## iii. Table of contents

- A. Derivatives of a symbol identified by its profile
- B. The diagonal components
- C. The Ricci scalar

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

/-- The derivative of the profile `-r f(r)`, carried by `Γ^θ_{θθ}` and `Γ^r_{φφ}`. -/
lemma deriv_neg_mul (f : ℝ → ℝ) (r : ℝ) (hf : DifferentiableAt ℝ f r) :
    deriv (fun s : ℝ => -(s * f s)) r = -(f r + r * deriv f r) := by
  simp only [deriv.fun_neg', differentiableAt_fun_id, hf, deriv_fun_mul, deriv_id'', one_mul,
    neg_add_rev]

/-- The derivative of the polar profile `-sin θ cos θ`, carried by `Γ^φ_{θφ}`. -/
lemma deriv_neg_sin_mul_cos (θ : ℝ) :
    deriv (fun s : ℝ => -(Real.sin s * Real.cos s)) θ = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
  simp only [deriv.fun_neg', Real.differentiableAt_sin, Real.differentiableAt_cos,
    deriv_fun_mul, Real.deriv_sin, Real.deriv_cos', mul_neg, neg_add_rev, neg_neg]
  ring

/-- The derivative of `cot θ`, carried by `Γ^φ_{θφ}` and `Γ^φ_{φθ}`. -/
lemma deriv_cos_div_sin (θ : ℝ) (h : Real.sin θ ≠ 0) :
    deriv (fun s : ℝ => Real.cos s / Real.sin s) θ = -((Real.sin θ ^ 2)⁻¹) := by
  simp only [Real.differentiableAt_cos, Real.differentiableAt_sin, ne_eq, h, not_false_eq_true,
    deriv_fun_div, Real.deriv_cos', neg_mul, Real.deriv_sin]
  field_simp [h]
  nlinarith [Real.sin_sq_add_cos_sq θ]

namespace StaticSphericalMetric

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
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j μ : Fin 1 ⊕ Fin 3) (h : ∀ y : SpaceTime 3, S.christoffel y k i j = 0) :
    ∂_ μ (fun y => S.toCoordinateMetric.christoffel y k i j) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds μ (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => S.christoffel y k i j) = fun _ => 0 := by
    funext y
    exact h y
  rw [hc, SpaceTime.deriv_const_at]

/-- The radial derivative of a symbol whose profile is `1/r`, such as `Γ^θ_{rθ}` and `Γ^θ_{θr}`,
in whichever order its lower indices are written. -/
lemma deriv_christoffel_one_div_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) (h : ∀ y : SpaceTime 3, S.christoffel y k i j = 1 / radius y) :
    ∂_ (Sum.inr 0) (fun y => S.toCoordinateMetric.christoffel y k i j) x =
      deriv (fun s : ℝ => 1 / s) (radius x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => S.christoffel y k i j) = fun y => 1 / radius y := by
    funext y
    exact h y
  rw [hc, deriv_comp_radius (fun s : ℝ => 1 / s) x
    (differentiableAt_const 1 |>.div differentiableAt_id hx.1) (Sum.inr 0)]
  simp

/-- The polar derivative of a symbol whose profile is `cos θ / sin θ`, such as `Γ^φ_{θφ}` and
`Γ^φ_{φθ}`, in whichever order its lower indices are written. -/
lemma deriv_christoffel_cot (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3)
    (h : ∀ y : SpaceTime 3, S.christoffel y k i j = Real.cos (polar y) / Real.sin (polar y)) :
    ∂_ (Sum.inr 1) (fun y => S.toCoordinateMetric.christoffel y k i j) x =
      deriv (fun s : ℝ => Real.cos s / Real.sin s) (polar x) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_eq S x hx hcont hd k i j)]
  have hc : (fun y : SpaceTime 3 => S.christoffel y k i j) =
      fun y => Real.cos (polar y) / Real.sin (polar y) := by
    funext y
    exact h y
  rw [hc, deriv_comp_polar (fun s : ℝ => Real.cos s / Real.sin s) x
    (Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2) (Sum.inr 1)]
  simp

/-!

## B. The diagonal components

Each component is the trace of the Riemann tensor over one index of each pair, so the four terms of
the sum over `ρ` collapse to the two or three whose symbol does not vanish. Every surviving term is
a radial or polar derivative of a tabulated symbol, and the vanishing ones are removed by
`deriv_christoffel_of_zero`, which leaves an identity in the profile that `field_simp` and `ring`
close.

-/

/-- `Ric_{tt} = f (r f'' + 2 f') / (2 r)` for a static spherically symmetric metric. -/
lemma ricci_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inl 0) =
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

/-- `Ric_{rr} = -(r f'' + 2 f') / (2 r f)` for a static spherically symmetric metric. -/
lemma ricci_rr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 0) =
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
    sub_zero, zero_ne_one, or_true, zero_sub, one_div, zero_add, deriv_inv]
  field_simp [hx.1, hf0]
  ring

/-- `Ric_{θθ} = 1 - f - r f'` for a static spherically symmetric metric. -/
lemma ricci_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 1) =
      1 - S.metricFn (radius x) - radius x * deriv S.metricFn (radius x) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_rthetatheta S x hx hcont hf,
    deriv_neg_mul S.metricFn (radius x) hf,
    deriv_christoffel_cot S x hx hcont hd (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
      (by intro y; simp [christoffel]),
    deriv_cos_div_sin (polar x) hx.2.2]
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

/-- `Ric_{φφ} = (1 - f - r f') sin²θ` for a static spherically symmetric metric. -/
lemma ricci_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 2) =
      (1 - S.metricFn (radius x) - radius x * deriv S.metricFn (radius x)) *
        Real.sin (polar x) ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 0),
    deriv_neg_mul S.metricFn (radius x) hf,
    deriv_christoffel_thetaphiphi S x hx hcont,
    deriv_neg_sin_mul_cos (polar x)]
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

## C. The Ricci scalar

Contracting the diagonal Ricci tensor against the diagonal inverse metric leaves the single sum
`∑ σ, g^{σσ} Ric_{σσ}`, that is `-(1/f) Ric_{tt} + f Ric_{rr} + r⁻² Ric_{θθ} + r⁻² sin⁻²θ Ric_{φφ}`.
The `sin²θ` of `Ric_{φφ}` cancels the `sin⁻²θ` of the inverse metric, so the scalar depends on the
radius alone.

-/

/-- `R = (-r² f'' - 4 r f' - 2 f + 2) / r²` for a static spherically symmetric metric. -/
lemma ricciScalar_eq (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    S.toCoordinateMetric.ricciScalar x =
      (-((radius x) ^ 2) * deriv (deriv S.metricFn) (radius x) -
          4 * radius x * deriv S.metricFn (radius x) - 2 * S.metricFn (radius x) + 2) /
        (radius x) ^ 2 := by
  rw [CoordinateMetric.ricciScalar_eq_diag S.toCoordinateMetric x (fun k l hkl => by
    simp [hkl])]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    toCoordinateMetric_ginvComp, ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi]
  rw [ricci_tt S x hx hcont hd hf hf0 hf', ricci_rr S x hx hcont hd hf hf0 hf',
    ricci_thetatheta S x hx hcont hd hf hf0, ricci_phiphi S x hx hcont hd hf hf0]
  field_simp [hx.1, hx.2.2, hf0]
  ring

end StaticSphericalMetric

end Metrics.Spherical

end GeneralRelativity
