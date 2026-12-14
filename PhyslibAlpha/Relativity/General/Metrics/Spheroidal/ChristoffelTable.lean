/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The complete Christoffel table of the static spheroidal metric

All sixty-four Levi-Civita symbols of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² +
a² sinh²ξ sin²η dφ²`, as a single closed-form function.

## i. Overview

The curvature components are built from the connection and from products of the connection with
itself, so they need the vanishing entries of the connection as explicit zeros and not only the nine
nonvanishing symbols of `Spheroidal/Christoffel.lean`. This module records the whole table as a
single function of the chart coordinates, and proves that the computed symbols of
`toCoordinateMetric` agree with it at every regular point where the radial metric function is
differentiable.

Each angular entry is a quotient by the scale `A² = a²(sinh²ξ + sin²η)` or by the axial scale
`B² = a² sinh²ξ sin²η`, so the agreement proof clears denominators with those scales nonzero; the
two entries with an upper time or upper radial index need `f ≠ 0`, and `a ≠ 0`, `sinh ξ ≠ 0`,
`sin η ≠ 0` are what is left of the two scales being nonzero.

## ii. Key results

- `SpheroidalMetric.christoffel` : the closed-form table of all sixty-four symbols.
- `SpheroidalMetric.christoffel_eq` : agreement of the computed symbols with the table, and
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

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-!

## A. The table

The entries are grouped by their upper index. `Γ^t_{tξ}`, `Γ^ξ_{tt}` and `Γ^ξ_{ξξ}` take the profile
alone, the two symbols with an upper radial index and two angular lower indices carry the profile
with no denominator, and every other angular entry is a quotient by `A²` or by `B²`.

-/

/-- Closed-form table of all sixty-four Christoffel symbols of the static spheroidal metric
`ds² = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² + a² sinh²ξ sin²η dφ²`. -/
noncomputable def christoffel (S : SpheroidalMetric) (x : SpaceTime 3)
    (k i j : Fin 1 ⊕ Fin 3) : ℝ :=
  if k = Sum.inl 0 then
    (if (i = Sum.inl 0 ∧ j = Sum.inr 0) ∨ (i = Sum.inr 0 ∧ j = Sum.inl 0) then
      deriv S.metricFn (radialCoord x) / (2 * S.metricFn (radialCoord x)) else 0)
  else if k = Sum.inr 0 then
    (if i = Sum.inl 0 ∧ j = Sum.inl 0 then
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) / 2
     else if i = Sum.inr 0 ∧ j = Sum.inr 0 then
       -(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x))
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
       -(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
         Real.cosh (radialCoord x))
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
         Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)
     else 0)
  else if k = Sum.inr 1 then
    (if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
       S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
       S.a ^ 2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) / S.scale x
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
         Real.cos (polarAngle x) / S.scale x)
     else 0)
  else
    (if (i = Sum.inr 0 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 0) then
       S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
         Real.sin (polarAngle x) ^ 2) / S.axialScale x
     else if (i = Sum.inr 1 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 1) then
       S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
         Real.cos (polarAngle x)) / S.axialScale x
     else 0)

/-!

## B. Agreement with the computed symbols

-/

/-- The focal parameter is nonzero on the regular chart, since the axial scale is nonzero there. -/
lemma a_ne_zero (S : SpheroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular) : S.a ≠ 0 := by
  intro h
  exact hx.2.2 (by simp [axialScale, h])

/-- The spheroidal radial coordinate avoids the focal point on the regular chart. -/
lemma sinh_ne_zero (S : SpheroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular) :
    Real.sinh (radialCoord x) ≠ 0 := by
  intro h
  exact hx.2.2 (by simp [axialScale, h])

/-- The angular coordinate avoids the axis on the regular chart. -/
lemma sin_ne_zero (S : SpheroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular) :
    Real.sin (polarAngle x) ≠ 0 := by
  intro h
  exact hx.2.2 (by simp [axialScale, h])

/-- The scale `a²(sinh²ξ + sin²η)` is nonzero on the regular chart, in unfolded form. -/
lemma sinh_sq_add_sin_sq_ne_zero (S : SpheroidalMetric) {x : SpaceTime 3}
    (hx : x ∈ S.regular) :
    Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2 ≠ 0 := by
  intro h
  exact hx.2.1 (by simp [scale, h])

-- TODO(dedup): duplicate of `StaticSphericalMetric.eventually_regular`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The regular chart is open wherever the radial metric function is continuous. -/
lemma eventually_regular (S : SpheroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) : ∀ᶠ y in nhds x, y ∈ S.regular := by
  have hR : ContinuousAt (fun y : SpaceTime 3 => radialCoord y) x :=
    (differentiableAt_coord (Sum.inr 0) x).continuousAt
  have hP : ContinuousAt (fun y : SpaceTime 3 => polarAngle y) x :=
    (differentiableAt_coord (Sum.inr 1) x).continuousAt
  have hf : ContinuousAt (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    hcont.comp hR
  have hsc : ContinuousAt (fun y : SpaceTime 3 => S.scale y) x := by
    simp only [scale]
    exact continuousAt_const.mul
      (((Real.continuous_sinh.continuousAt.comp hR).pow 2).add
        ((Real.continuous_sin.continuousAt.comp hP).pow 2))
  have hasc : ContinuousAt (fun y : SpaceTime 3 => S.axialScale y) x := by
    simp only [axialScale]
    exact continuousAt_const.mul
      (((Real.continuous_sinh.continuousAt.comp hR).pow 2).mul
        ((Real.continuous_sin.continuousAt.comp hP).pow 2))
  filter_upwards [hf.eventually_ne hx.1, hsc.eventually_ne hx.2.1,
    hasc.eventually_ne hx.2.2] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Every coordinate Christoffel symbol of the static spheroidal metric agrees with the closed-form
table at a regular point where the radial metric function is differentiable. -/
lemma christoffel_eq (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (k i j : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.christoffel x k i j = S.christoffel x k i j := by
  have ha : S.a ≠ 0 := a_ne_zero S hx
  have hf0 : S.metricFn (radialCoord x) ≠ 0 := hx.1
  have hA : S.scale x ≠ 0 := hx.2.1
  have hB : S.axialScale x ≠ 0 := hx.2.2
  have hs : Real.sinh (radialCoord x) ≠ 0 := sinh_ne_zero S hx
  have hc : Real.sin (polarAngle x) ≠ 0 := sin_ne_zero S hx
  have hS : Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2 ≠ 0 :=
    sinh_sq_add_sin_sq_ne_zero S hx
  rw [christoffel_eq_diag S x k i j]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp [christoffel]
  all_goals
    simp only [deriv_neg_metricFn_any S x hf, deriv_inv_metricFn_any S x hf hf0,
      deriv_scale_any S x, deriv_axialScale_any S x]
  all_goals
    simp [scale, axialScale]
  all_goals
    field_simp [ha, hf0, hA, hB, hs, hc, hS]

/-- Neighbourhood equality between the computed Christoffel symbols and the closed-form table,
around any regular point at which the radial metric function is differentiable on a
neighbourhood. -/
lemma eventual_christoffel_eq (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => S.toCoordinateMetric.christoffel y k i j) =ᶠ[nhds x]
      fun y => S.christoffel y k i j := by
  filter_upwards [eventually_regular S hx hcont,
    (differentiableAt_coord (Sum.inr 0) x).continuousAt.tendsto.eventually hd] with y hy hydiff
  exact christoffel_eq S y hy hydiff k i j

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
