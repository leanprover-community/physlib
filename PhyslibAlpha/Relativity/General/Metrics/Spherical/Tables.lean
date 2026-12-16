/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The Christoffel table of a static spherically symmetric metric

All sixty-four Levi-Civita Christoffel symbols of `diag(-f(r), f(r)⁻¹, r², r² sin²θ)` as one
closed-form function, with agreement against the computed symbols.

## i. Overview

Curvature computations need every Christoffel symbol, including the fifty-five entries that vanish,
because they enter the connection products of the Riemann tensor as explicit zeros. This module
therefore records the whole table as a single closed-form function `christoffel`, and proves that
the Christoffel symbols of `toCoordinateMetric` agree with it at every regular point where the
radial metric function is differentiable, pointwise and on a neighbourhood. The entries are read off
the diagonal reduction of `Metrics/Spherical/Christoffel.lean`, and the agreement proof clears the
denominators with `r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0` from the regularity hypothesis.

## ii. Key results

- `Metrics.Spherical.christoffel` : the closed-form table of all sixty-four symbols.
- `Metrics.Spherical.christoffel_eq` : agreement of the computed symbols with the table at a
  regular point.
- `Metrics.Spherical.eventual_christoffel_eq` : the same agreement on a neighbourhood.

## iii. Table of contents

- A. The complete Christoffel table

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 (Sec. 23.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. The complete Christoffel table

The nine nonvanishing symbols of `Metrics/Spherical/Christoffel.lean` together with the fifty-five
vanishing ones, as a single closed-form function. The entries are read off the diagonal formula of
that module, and the agreement proof clears the denominators with `r ≠ 0`, `f(r) ≠ 0` and
`sin θ ≠ 0` from the regularity hypothesis.

-/

/-- Closed-form table of all sixty-four Christoffel symbols of a static spherically symmetric metric
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`. -/
noncomputable def christoffel (S : StaticSphericalMetric) (x : SpaceTime 3)
    (k i j : Fin 1 ⊕ Fin 3) : ℝ :=
  if k = Sum.inl 0 then
    (if (i = Sum.inl 0 ∧ j = Sum.inr 0) ∨ (i = Sum.inr 0 ∧ j = Sum.inl 0) then
      deriv S.metricFn (radius x) / (2 * S.metricFn (radius x)) else 0)
  else if k = Sum.inr 0 then
    (if i = Sum.inl 0 ∧ j = Sum.inl 0 then S.metricFn (radius x) * deriv S.metricFn (radius x) / 2
     else if i = Sum.inr 0 ∧ j = Sum.inr 0 then
       -(deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x))
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then -(radius x * S.metricFn (radius x))
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(radius x * S.metricFn (radius x) * Real.sin (polar x) ^ 2)
     else 0)
  else if k = Sum.inr 1 then
    (if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then 1 / radius x
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then -(Real.sin (polar x) * Real.cos (polar x))
     else 0)
  else
    (if (i = Sum.inr 0 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 0) then 1 / radius x
     else if (i = Sum.inr 1 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 1) then
       Real.cos (polar x) / Real.sin (polar x)
     else 0)

/-- Every coordinate Christoffel symbol of the static spherical metric agrees with the closed-form
table at a regular point where the radial metric function is differentiable. -/
lemma christoffel_eq (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (k i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).christoffel x k i j = christoffel S x k i j := by
  rw [CoordinateMetric.christoffel_diag _ x k i j fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp only [christoffel, toCoordinateMetric_gComp, toCoordinateMetric_ginvComp,
      gComp, StaticDiagonal.gComp, components, spatialDiag,
      deriv_neg_metricFn_radius S x hf, deriv_inv_metricFn_radius S x hf hf0,
      deriv_radius_sq, deriv_radius_sq_sin_sq,
      ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi,
      reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      deriv_inv_metricFn S hf hf0, SpaceTime.deriv_const_at, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      true_and, false_and, or_false, or_true, and_false]
    field_simp [hx.1, hx.2.2, hf0]
    ring

/-- Neighbourhood equality between the computed Christoffel symbols and the closed-form table,
around any regular point at which the radial metric function is differentiable on a neighbourhood.
-/
lemma eventual_christoffel_eq (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s) (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => (toCoordinateMetric S).christoffel y k i j)
      =ᶠ[nhds x] fun y => christoffel S y k i j := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiableAt_coord (Sum.inr 0) x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_eq S y hy hydiff hy.2.1 k i j

end Metrics.Spherical

end GeneralRelativity
