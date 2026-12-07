/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.StaticSpherical.ChristoffelDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The complete static spherical Christoffel table

All sixty-four coordinate Christoffel symbols of a static spherically symmetric metric, as a single
closed-form function of the metric components.

## i. Overview

`StaticSpherical/Christoffel.lean` identifies the nine nonvanishing symbols one by one; curvature
computations need the remaining fifty-five entries as well, because they enter the connection
products in the Riemann tensor as explicit zeros. This module records the whole table as a single
if-then-else function `christoffelComp` and proves that the computed Christoffel symbols of
`toCoordinateMetric` agree with it, at every regular point where the radial metric function is
differentiable.

The proof reduces each entry with `CoordinateMetric.christoffel_diag`, differentiates the diagonal
metric components (`deriv_neg_metricFn_radius`, `deriv_inv_metricFn_radius`,
`deriv_radius_sq_profile`, `deriv_radius_sq_sin_sq`), and clears denominators with
`r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0` from the regularity hypothesis. The table is therefore
available pointwise (`christoffel_eq`) and on a neighbourhood (`eventual_christoffel_eq`), which is
what the congruence lemmas of `StaticSpherical/ChristoffelDeriv.lean` require.

## ii. Key results

- `StaticSphericalMetric.christoffelComp` : the closed-form table of all sixty-four symbols.
- `StaticSphericalMetric.christoffel_eq` : agreement of the computed symbols with the table at a
  regular point.
- `StaticSphericalMetric.eventual_christoffel_eq` : the same agreement on a neighbourhood.

## iii. Table of contents

- A. Derivatives of the metric component profiles
- B. The Christoffel table

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace StaticSpherical

namespace StaticSphericalMetric

/-!

## A. Derivatives of the metric component profiles

The diagonal metric components are `-f`, `f⁻¹`, `r²` and `r² sin²θ`; their spacetime derivatives
follow from the chain rules `deriv_comp_radius` and `deriv_comp_polar`.

-/

/-- Spacetime derivative of the `g_tt` profile `-f ∘ r`. -/
lemma deriv_neg_metricFn_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => -S.metricFn (radius y)) x =
      -(deriv S.metricFn (radius x) * (if μ = Sum.inr 0 then 1 else 0)) := by
  rw [deriv_comp_radius (fun s : ℝ => -S.metricFn s) x hf.neg μ]
  by_cases h : μ = Sum.inr 0 <;> simp [h]

/-- Spacetime derivative of the `g_rr` profile `f⁻¹ ∘ r`. -/
lemma deriv_inv_metricFn_radius (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => (S.metricFn (radius y))⁻¹) x =
      deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x) *
        (if μ = Sum.inr 0 then 1 else 0) :=
  deriv_comp_radius (fun s : ℝ => (S.metricFn s)⁻¹) x (hf.inv hf0) μ

/-- Spacetime derivative of the `g_θθ` profile `r²`. -/
lemma deriv_radius_sq_profile (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y ^ 2) x = 2 * radius x * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [deriv_comp_radius (fun s : ℝ => s ^ 2) x (differentiableAt_id.pow 2) μ]
  have hd : deriv (fun s : ℝ => s ^ 2) (radius x) = 2 * radius x := by
    simp [pow_two]
    ring
  rw [hd]

/-- Spacetime derivative of the `g_φφ` profile `r² sin²θ`. -/
lemma deriv_radius_sq_sin_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y ^ 2 * Real.sin (polar y) ^ 2) x =
      (2 * radius x * Real.sin (polar x) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  rw [deriv_mul' μ (fun y => radius y ^ 2) (fun y => Real.sin (polar y) ^ 2) x
    ((differentiable_radius x).pow 2) (differentiable_sin_polar_sq x)]
  rw [deriv_radius_sq_profile]
  have hp : deriv (fun s : ℝ => Real.sin s ^ 2) (polar x) =
      2 * Real.sin (polar x) * Real.cos (polar x) := by
    simp [pow_two]
    ring
  rw [deriv_comp_polar (fun s : ℝ => Real.sin s ^ 2) x (Real.differentiableAt_sin.pow 2) μ, hp]
  ring

/-!

## B. The Christoffel table

The nine symbols of `StaticSpherical/Christoffel.lean` together with the fifty-five vanishing
entries, as a single closed-form function.

-/

/-- Closed-form table of all sixty-four Christoffel symbols of a static spherically symmetric metric
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`. -/
noncomputable def christoffelComp (S : StaticSphericalMetric) (x : SpaceTime 3)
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
lemma christoffel_eq (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (k i j : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.christoffel x k i j = S.christoffelComp x k i j := by
  rw [CoordinateMetric.christoffel_diag _ x k i j fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp only [christoffelComp, toCoordinateMetric_gComp, toCoordinateMetric_ginvComp,
      gComp, spatialDiag,
      deriv_neg_metricFn_radius S x hf, deriv_inv_metricFn_radius S x hf hf0,
      deriv_radius_sq_profile, deriv_radius_sq_sin_sq,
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
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s) (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => S.toCoordinateMetric.christoffel y k i j)
      =ᶠ[nhds x] fun y => S.christoffelComp y k i j := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiable_radius x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_eq S y hy hydiff hy.2.1 k i j

end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity
