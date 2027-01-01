/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The complete Christoffel table of the static toroidal metric

All sixty-four Levi-Civita symbols of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² + a² sinh²ξ D⁻² dφ²`
with `D = cosh ξ - cos η`, as a single closed-form function.

## i. Overview

The curvature components are built from the connection and from products of the connection with
itself, so they need the vanishing entries of the connection as explicit zeros and not only the nine
nonvanishing symbols of `Toroidal/Christoffel.lean`. This module records the whole table as a single
function of the chart coordinates, and proves that the computed symbols of `toCoordinateMetric`
agree with it at every regular point where the radial metric function is differentiable.

Each entry is a quotient by `D` or a power of `D`, so the agreement proof clears denominators with
`D ≠ 0`; the two entries with an upper time or upper radial index need `f ≠ 0` on top, and the axial
symbol `Γ^φ_{ξφ}` needs `sinh ξ ≠ 0`.

## ii. Key results

- `ToroidalMetric.christoffel` : the closed-form table of all sixty-four symbols, with
  `christoffel_symm_lower` its symmetry in the two lower indices.
- `ToroidalMetric.christoffel_eq` : agreement of the computed symbols with the table, and
  `eventual_christoffel_eq` the same on a neighbourhood of a regular point.

## iii. Table of contents

- A. The table
- B. Agreement with the computed symbols

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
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

## A. The table

The entries are grouped by their upper index. `Γ^t_{tξ}`, `Γ^ξ_{tt}` and `Γ^ξ_{ξξ}` take the profile
alone, the angular ones are quotients by `D`, and the entries with an upper radial index carry `f`
and a power of `D` in the denominator.

-/

/-- Closed-form table of all sixty-four Christoffel symbols of the static toroidal metric
`ds² = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² + a² sinh²ξ D⁻² dφ²`, with `D = cosh ξ - cos η`. -/
noncomputable def christoffel (S : ToroidalMetric) (x : SpaceTime 3)
    (k i j : Fin 1 ⊕ Fin 3) : ℝ :=
  if k = Sum.inl 0 then
    (if (i = Sum.inl 0 ∧ j = Sum.inr 0) ∨ (i = Sum.inr 0 ∧ j = Sum.inl 0) then
      deriv S.metricFn (xiCoord x) / (2 * S.metricFn (xiCoord x)) else 0)
  else if k = Sum.inr 0 then
    (if i = Sum.inl 0 ∧ j = Sum.inl 0 then
      S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) / 2
     else if i = Sum.inr 0 ∧ j = Sum.inr 0 then
       -(deriv S.metricFn (xiCoord x)) / (2 * S.metricFn (xiCoord x))
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
       S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) /
         (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
           (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
         (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3)
     else 0)
  else if k = Sum.inr 1 then
    (if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
       -(Real.sinh (xiCoord x)) / (Real.cosh (xiCoord x) - Real.cos (etaCoord x))
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
       -(Real.sin (etaCoord x)) / (Real.cosh (xiCoord x) - Real.cos (etaCoord x))
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       Real.sinh (xiCoord x) ^ 2 * Real.sin (etaCoord x) /
         (Real.cosh (xiCoord x) - Real.cos (etaCoord x))
     else 0)
  else
    (if (i = Sum.inr 0 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 0) then
       (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
         (Real.sinh (xiCoord x) * (Real.cosh (xiCoord x) - Real.cos (etaCoord x)))
     else if (i = Sum.inr 1 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 1) then
       -(Real.sin (etaCoord x)) / (Real.cosh (xiCoord x) - Real.cos (etaCoord x))
     else 0)

/-- The table is symmetric in its two lower indices, which is what the Levi-Civita symbols of a
metric with vanishing torsion are. -/
lemma christoffel_symm_lower (S : ToroidalMetric) (x : SpaceTime 3) (k i j : Fin 1 ⊕ Fin 3) :
    christoffel S x k i j = christoffel S x k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [christoffel]

/-!

## B. Agreement with the computed symbols

-/

/-- Every coordinate Christoffel symbol of the static toroidal metric agrees with the closed-form
table at a regular point where the radial metric function is differentiable. -/
lemma christoffel_eq (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) (k i j : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.christoffel x k i j = S.christoffel x k i j := by
  have ha : S.a ≠ 0 := a_ne_zero S hx
  have hf0 : S.metricFn (xiCoord x) ≠ 0 := hx.1
  have hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0 := conformal_ne_zero S hx
  have hs : Real.sinh (xiCoord x) ≠ 0 := sinh_ne_zero S hx
  rw [christoffel_eq_diag S x k i j]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp (config := { failIfUnchanged := false }) [christoffel]
  all_goals
    simp (config := { failIfUnchanged := false })
      [deriv_metricFn_neg S x hf, deriv_inv_metricFn S x hf hf0,
        deriv_scale_any S x hD, deriv_axialScale_any S x hD]
  all_goals
    simp (config := { failIfUnchanged := false }) [scale, axialScale]
  all_goals
    field_simp [ha, hf0, hD, hs]


/-- Neighbourhood equality between the computed Christoffel symbols and the closed-form table,
around any regular point at which the radial metric function is differentiable on a
neighbourhood. -/
lemma eventual_christoffel_eq (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => S.toCoordinateMetric.christoffel y k i j) =ᶠ[nhds x]
      fun y => S.christoffel y k i j := by
  filter_upwards [eventually_regular S hx hcont,
    (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt.tendsto.eventually hd]
      with y hy hydiff
  exact christoffel_eq S y hy hydiff k i j

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
