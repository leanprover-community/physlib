/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.StaticSpherical.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Christoffel symbols of a static spherically symmetric metric

The nine nonvanishing Levi-Civita Christoffel symbols of `diag(-f(r), f(r)⁻¹, r², r² sin²θ)`.

## i. Overview

The Levi-Civita connection of the static spherically symmetric metric is diagonal in the sense that
`Γ^k_{ij}` is nonzero only when the two lower indices agree with the metric's nonzero entries, and
`CoordinateMetric.christoffel_diag` reduces each symbol to
`(1/2) g^{kk} (∂_i g_{jk} + ∂_j g_{ik} - ∂_k g_{ij})` because the inverse metric is diagonal. With
the component derivatives of `StaticSpherical/Derivatives.lean` this gives
`Γ^t_{tr} = f'/(2f)`, `Γ^r_{tt} = f f'/2`, `Γ^r_{rr} = -f'/(2f)`, `Γ^r_{θθ} = -r f`,
`Γ^r_{φφ} = -r f sin²θ`, `Γ^θ_{rθ} = Γ^φ_{rφ} = 1/r`, `Γ^θ_{φφ} = -sin θ cos θ` and
`Γ^φ_{θφ} = cos θ / sin θ`, all on the regular chart `r ≠ 0`, `f ≠ 0`, `sin θ ≠ 0`. Since the
connection is symmetric in its lower indices, these nine determine the symbols with the lower
indices interchanged.

Curvature computations need the remaining fifty-five entries as well, because they enter the
connection products of the Riemann tensor as explicit zeros. Section B therefore records the whole
table as a single closed-form function `christoffelComp`, and proves that the computed Christoffel
symbols of `toCoordinateMetric` agree with it at every regular point where the radial metric
function is differentiable, pointwise and on a neighbourhood.

## ii. Key results

- `StaticSphericalMetric.deriv_inv_metricFn` : the derivative of `f(r)⁻¹` is `-f'/f²`.
- `StaticSphericalMetric.christoffel_ttr`, `_rtt`, `_rrr` : the radial symbols `Γ^t_{tr}`,
  `Γ^r_{tt}` and `Γ^r_{rr}`.
- `StaticSphericalMetric.christoffel_rthetatheta`, `_rphiphi` : the angular `Γ^r_{θθ}` and
  `Γ^r_{φφ}`.
- `StaticSphericalMetric.christoffel_thetathetar`, `_thetaphiphi` : the `Γ^θ_{rθ}` and
  `Γ^θ_{φφ}`.
- `StaticSphericalMetric.christoffel_phiphir`, `_phiphitheta` : the `Γ^φ_{rφ}` and `Γ^φ_{θφ}`.
- `StaticSphericalMetric.christoffelComp` : the closed-form table of all sixty-four symbols.
- `StaticSphericalMetric.christoffel_eq` : agreement of the computed symbols with the table at a
  regular point, and `StaticSphericalMetric.eventual_christoffel_eq` the same on a neighbourhood.

## iii. Table of contents

- A. The nine nonvanishing symbols
- B. The complete Christoffel table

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

namespace StaticSpherical

namespace StaticSphericalMetric

/-!

## A. The nine nonvanishing symbols

Every symbol is the diagonal reduction of the Christoffel formula, followed by the component
derivatives of `StaticSpherical/Derivatives.lean` and the diagonal entries of the inverse metric.

-/

/-- The derivative of `f(r)⁻¹` is `-f'/f²`. -/
lemma deriv_inv_metricFn (S : StaticSphericalMetric) {x : SpaceTime 3}
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    deriv (fun s : ℝ => (S.metricFn s)⁻¹) (radius x) =
      -(deriv S.metricFn (radius x)) / (S.metricFn (radius x)) ^ 2 :=
  (hf.hasDerivAt.inv hf0).deriv

/-- `Γ^t_{tr} = f'/(2f)`. -/
lemma christoffel_ttr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) :
    S.toCoordinateMetric.christoffel x (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
      deriv S.metricFn (radius x) / (2 * S.metricFn (radius x)) := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_tt]
  repeat' first
    | rw [deriv_gComp_off S x (a := Sum.inl 0) (b := Sum.inr 0) (by decide)]
    | rw [deriv_gComp_tt S x 0 hf]
    | rw [deriv_gComp_off S x (a := Sum.inr 0) (b := Sum.inl 0) (by decide)]
  simp only [reduceIte]
  field_simp [hx.1, hx.2.1, hx.2.2]
  ring

/-- `Γ^r_{tt} = f f'/2`. -/
lemma christoffel_rtt (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) =
      S.metricFn (radius x) * deriv S.metricFn (radius x) / 2 := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_rr]
  repeat' first
    | rw [deriv_gComp_tt S x 0 hf]
    | rw [deriv_gComp_off S x (a := Sum.inl 0) (b := Sum.inr 0) (by decide)]
  simp only [reduceIte]
  field_simp [hx.1, hx.2.1, hx.2.2]
  ring

/-- `Γ^r_{rr} = -f'/(2f)`. -/
lemma christoffel_rrr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) =
      -(deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x)) := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_rr]
  repeat' first
    | rw [deriv_gComp_rr S x hf hx.2.1]
  rw [deriv_inv_metricFn S hf hx.2.1]
  simp only [reduceIte]
  field_simp [hx.1, hx.2.1, hx.2.2]
  ring

/-- `Γ^r_{θθ} = -r f`. -/
lemma christoffel_rthetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) =
      -(radius x * S.metricFn (radius x)) := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_rr]
  repeat' first
    | rw [deriv_gComp_thetatheta]
    | rw [deriv_gComp_off S x (a := Sum.inr 1) (b := Sum.inr 0) (by decide)]
  simp only [reduceIte]
  field_simp [hx.1, hx.2.1, hx.2.2]
  ring

/-- `Γ^r_{φφ} = -r f sin²θ`. -/
lemma christoffel_rphiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) =
      -(radius x * S.metricFn (radius x) * Real.sin (polar x) ^ 2) := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_rr]
  repeat' first
    | rw [deriv_gComp_phiphi_radial]
    | rw [deriv_gComp_off S x (a := Sum.inr 2) (b := Sum.inr 0) (by decide)]
  ring

/-- `Γ^θ_{rθ} = 1/r`. -/
lemma christoffel_thetathetar (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      1 / radius x := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_thetatheta]
  repeat' first
    | rw [deriv_gComp_thetatheta]
    | rw [deriv_gComp_off S x (a := Sum.inr 0) (b := Sum.inr 1) (by decide)]
  simp only [reduceIte]
  field_simp [hx.1, hx.2.1, hx.2.2]
  ring

/-- `Γ^θ_{φφ} = -sin θ cos θ`. -/
lemma christoffel_thetaphiphi (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) =
      -(Real.sin (polar x) * Real.cos (polar x)) := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_thetatheta]
  repeat' first
    | rw [deriv_gComp_phiphi_polar]
    | rw [deriv_gComp_off S x (a := Sum.inr 2) (b := Sum.inr 1) (by decide)]
  field_simp [hx.1]
  ring

/-- `Γ^φ_{rφ} = 1/r`. -/
lemma christoffel_phiphir (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      1 / radius x := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_phiphi]
  repeat' first
    | rw [deriv_gComp_phiphi_radial]
    | rw [deriv_gComp_off S x (a := Sum.inr 0) (b := Sum.inr 2) (by decide)]
  field_simp [hx.1, hx.2.2]
  ring

/-- `Γ^φ_{θφ} = cos θ / sin θ`. -/
lemma christoffel_phiphitheta (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      Real.cos (polar x) / Real.sin (polar x) := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_phiphi]
  repeat' first
    | rw [deriv_gComp_phiphi_polar]
    | rw [deriv_gComp_off S x (a := Sum.inr 1) (b := Sum.inr 2) (by decide)]
  field_simp [hx.1, hx.2.2]
  ring

/-!

## B. The complete Christoffel table

The nine symbols of section A together with the fifty-five vanishing entries, as a single
closed-form function. The entries are read off the diagonal formula of section A, and the
agreement proof clears the denominators with `r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0` from the
regularity hypothesis.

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
