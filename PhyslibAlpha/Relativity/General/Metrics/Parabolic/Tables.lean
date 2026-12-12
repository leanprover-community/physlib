/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Parabolic.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The complete Christoffel table of the static parabolic metric

All sixty-four Levi-Civita symbols of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² +
σ²τ² dφ²`, as a single closed-form function.

## i. Overview

The curvature components are built from the connection and from products of the connection with
itself, so they need the vanishing entries of the connection as explicit zeros and not only the
ten nonvanishing symbols of `Parabolic/Christoffel.lean`. This module records the whole table as a
single function of the chart coordinates, and proves that the computed symbols of
`toCoordinateMetric` agree with it at every regular point where the radial metric function is
differentiable.

Each axial entry is a quotient by the scale `A² = σ² + τ²` or by the axial scale `B² = σ²τ²`, so
the agreement proof clears denominators with those scales nonzero, and `f ≠ 0` clears the two
entries with an upper time or upper radial index. Splitting off the profile is what lets the
vanishing entries be decided: a field that reads the chart only through the radial coordinate has
no derivative in the time or axial directions.

## ii. Key results

- `ParabolicMetric.christoffel` : the closed-form table of all sixty-four symbols.
- `ParabolicMetric.christoffel_eq` : agreement of the computed symbols with the table, and
  `eventual_christoffel_eq` the same on a neighbourhood of a regular point.

## iii. Table of contents

- A. The table
- B. Agreement with the computed symbols
- C. Agreement on a neighbourhood

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
* P. M. Morse and R. H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Parabolic

namespace ParabolicMetric

/-!

## A. The table

The entries are grouped by their upper index. `Γ^t_{tσ}` takes the profile alone, the two symbols
with an upper radial index and two axial lower indices carry the profile with no denominator, every
entry with upper axial index `τ` is a quotient by `A² = σ² + τ²`, and the two entries with upper
index `φ` and one axial lower index collapse to `1/σ` and `1/τ`.

-/

/-- Closed-form table of all sixty-four Christoffel symbols of the static parabolic metric
`ds² = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`. -/
noncomputable def christoffel (S : ParabolicMetric) (x : SpaceTime 3)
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
       -(S.metricFn (radialCoord x) * radialCoord x)
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2)
     else 0)
  else if k = Sum.inr 1 then
    (if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then
      radialCoord x / S.scale x
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
       polarAngle x / S.scale x
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(radialCoord x ^ 2 * polarAngle x / S.scale x)
     else 0)
  else
    (if (i = Sum.inr 0 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 0) then
      (radialCoord x)⁻¹
     else if (i = Sum.inr 1 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 1) then
       (polarAngle x)⁻¹
     else 0)

/-!

## B. Agreement with the computed symbols

The vanishing entries are the ones that need a structural argument rather than algebra: a field
that reads the chart only through the radial coordinate is constant in the time and axial
directions, so its derivative there is zero.

-/

/-- A scalar field that reads the chart only through the radial coordinate has vanishing derivative
in every direction other than the radial one. -/
lemma deriv_comp_radial_other (_S : ParabolicMetric) (x : SpaceTime 3) (φ : ℝ → ℝ) (φ' : ℝ)
    (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) (hφ : HasDerivAt φ φ' (radialCoord x)) :
    ∂_ μ (fun y : SpaceTime 3 => φ (radialCoord y)) x = 0 := by
  simpa [radialCoord, hμ] using
    SpaceTime.deriv_comp_coord φ φ' (Sum.inr 0) x hφ μ

/-- The negative profile has vanishing derivative off the radial direction. -/
lemma deriv_neg_metricFn_other (S : ParabolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) (hd : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ μ (fun y : SpaceTime 3 => -S.metricFn (radialCoord y)) x = 0 := by
  have h := deriv_comp_radial_other S x (fun s : ℝ => -1 * S.metricFn s)
    (-1 * deriv S.metricFn (radialCoord x)) μ hμ (hd.hasDerivAt.const_mul (-1))
  simpa using h

/-- The inverse profile has vanishing derivative off the radial direction. -/
lemma deriv_inv_metricFn_other (S : ParabolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) (hd : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  have h := deriv_comp_radial_other S x (fun s : ℝ => (S.metricFn s)⁻¹)
    (-deriv S.metricFn (radialCoord x) / S.metricFn (radialCoord x) ^ 2) μ hμ
    (hd.hasDerivAt.inv hf0)
  simpa using h

/-- The negative profile differentiates to minus the derivative of the profile. -/
lemma deriv_neg_metricFn_radial (S : ParabolicMetric) (x : SpaceTime 3)
    (hd : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => -S.metricFn (radialCoord y)) x =
      -deriv S.metricFn (radialCoord x) := by
  have h : HasDerivAt (fun s : ℝ => -S.metricFn s) (-deriv S.metricFn (radialCoord x))
      (radialCoord x) := by
    have h' := (hd.hasDerivAt.const_mul (-1) :
      HasDerivAt (fun s : ℝ => -1 * S.metricFn s) (-1 * deriv S.metricFn (radialCoord x))
        (radialCoord x))
    simpa using h'
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -S.metricFn s) (-deriv S.metricFn (radialCoord x))
      (Sum.inr 0) x h (Sum.inr 0)

/-- The scale `A² = σ² + τ²` is constant along the time coordinate. -/
lemma deriv_scale_time (_S : ParabolicMetric) (x : SpaceTime 3) (i : Fin 1) :
    ∂_ (Sum.inl i) (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 + t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).add
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 + t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff (Sum.inl i)

/-- The axial scale `B² = σ²τ²` is constant along the time coordinate. -/
lemma deriv_axialScale_time (_S : ParabolicMetric) (x : SpaceTime 3) (i : Fin 1) :
    ∂_ (Sum.inl i) (fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 * t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 * polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).mul
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 * t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff (Sum.inl i)

/-- The inverse profile differentiates to minus the derivative over the profile squared. -/
lemma deriv_inv_metricFn_radial (S : ParabolicMetric) (x : SpaceTime 3)
    (hd : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      -deriv S.metricFn (radialCoord x) / S.metricFn (radialCoord x) ^ 2 := by
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹)
      (-deriv S.metricFn (radialCoord x) / S.metricFn (radialCoord x) ^ 2) (Sum.inr 0) x
      (hd.hasDerivAt.inv hf0) (Sum.inr 0)

/-- The scale `A² = σ² + τ²` differentiates to `2σ` along the radial coordinate. -/
lemma deriv_scale_radial (_S : ParabolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x =
      radialCoord x * 2 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 + t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).add
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle, mul_comm] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 + t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff (Sum.inr 0)

/-- The axial scale `B² = σ²τ²` differentiates to `2στ²` along the radial coordinate. -/
lemma deriv_axialScale_radial (_S : ParabolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2) x =
      radialCoord x * 2 * polarAngle x ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 * t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 * polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).mul
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle, mul_assoc, mul_comm, mul_left_comm] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 * t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff (Sum.inr 0)

/-- The scale `A² = σ² + τ²` differentiates to `2τ` along the axial coordinate. -/
lemma deriv_scale_polar (_S : ParabolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x =
      polarAngle x * 2 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 + t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).add
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle, mul_comm] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 + t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff (Sum.inr 1)

/-- The axial scale `B² = σ²τ²` differentiates to `2τσ²` along the axial coordinate. -/
lemma deriv_axialScale_polar (_S : ParabolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2) x =
      polarAngle x * 2 * radialCoord x ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 * t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 * polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).mul
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle, mul_assoc, mul_comm, mul_left_comm] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 * t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff (Sum.inr 1)

/-- The scale `A² = σ² + τ²` is constant along every coordinate other than the two axial ones. -/
lemma deriv_scale_other (_S : ParabolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (h0 : μ ≠ Sum.inr 0) (h1 : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 + t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 + polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).add
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle, h0, h1] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 + t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff μ

/-- The axial scale `B² = σ²τ²` is constant along every coordinate other than the two axial ones.
-/
lemma deriv_axialScale_other (_S : ParabolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (h0 : μ ≠ Sum.inr 0) (h1 : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      (fun s t : ℝ => s ^ 2 * t ^ 2) (radialCoord y) (polarAngle y)) x := by
    show DifferentiableAt ℝ (fun y : SpaceTime 3 =>
      radialCoord y ^ 2 * polarAngle y ^ 2) x
    exact ((differentiableAt_coord (Sum.inr 0) x).pow 2).mul
      ((differentiableAt_coord (Sum.inr 1) x).pow 2)
  simpa [radialCoord, polarAngle, h0, h1] using
    SpaceTime.deriv_comp_coord_pair (fun s t : ℝ => s ^ 2 * t ^ 2) (Sum.inr 0) (Sum.inr 1) x
      (by simp) hdiff μ

/-- The computed Christoffel symbols agree with the closed-form table. -/
lemma christoffel_eq (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hd : DifferentiableAt ℝ S.metricFn (radialCoord x)) (k i j : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.christoffel x k i j = S.christoffel x k i j := by
  have hf0 : S.metricFn (radialCoord x) ≠ 0 := hx.1
  have hfsq : S.metricFn (radialCoord x) ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  have hA : S.scale x ≠ 0 := hx.2.1
  have hB : S.axialScale x ≠ 0 := hx.2.2
  have hσ : radialCoord x ≠ 0 := fun h0 => hB (by simp [axialScale, h0])
  have hτ : polarAngle x ≠ 0 := fun h0 => hB (by simp [axialScale, h0])
  rw [christoffel_eq_diag S x k i j]
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp [christoffel, scale, axialScale, deriv_scale_radial S x,
      deriv_inv_metricFn_radial S x hd hf0,
      deriv_neg_metricFn_radial S x hd,
      deriv_neg_metricFn_other S x (Sum.inl 0) (by decide) hd,
      deriv_neg_metricFn_other S x (Sum.inr 1) (by decide) hd,
      deriv_neg_metricFn_other S x (Sum.inr 2) (by decide) hd,
      deriv_inv_metricFn_other S x (Sum.inl 0) (by decide) hd hf0,
      deriv_inv_metricFn_other S x (Sum.inr 1) (by decide) hd hf0,
      deriv_inv_metricFn_other S x (Sum.inr 2) (by decide) hd hf0,
      deriv_scale_time S x 0, deriv_axialScale_time S x 0,
      deriv_axialScale_radial S x, deriv_scale_polar S x, deriv_axialScale_polar S x,
      deriv_scale_other S x (Sum.inr 2) (by decide) (by decide),
      deriv_axialScale_other S x (Sum.inr 2) (by decide) (by decide)]
  all_goals
    field_simp [hσ, hτ, hf0, hfsq, hA, hB]

/-!

## C. Agreement on a neighbourhood

The curvature components need the table to agree with the computed connection on a whole
neighbourhood, so that the derivative of a vanishing entry can be taken.

-/

/-- The profile is eventually differentiable around a point where the radial coordinate is. -/
lemma eventual_metricFn_diff (S : ParabolicMetric) {x : SpaceTime 3}
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y) :=
  (differentiableAt_coord (Sum.inr 0) x).continuousAt.tendsto.eventually hd

/-- The profile is eventually nonzero around a regular point. -/
lemma eventually_metricFn_ne (S : ParabolicMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) :
    ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0 :=
  (hcont.comp (differentiableAt_coord (Sum.inr 0) x).continuousAt).eventually_ne hx.1

/-- Regularity holds on a neighbourhood of a regular point at which the profile is continuous. -/
lemma eventually_regular (S : ParabolicMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) :
    ∀ᶠ y in nhds x, y ∈ S.regular := by
  have hf : ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0 :=
    eventually_metricFn_ne S hx hcont
  have hσ2 : ContinuousAt (fun y : SpaceTime 3 => radialCoord y ^ 2) x :=
    (differentiableAt_coord (Sum.inr 0) x).continuousAt.pow 2
  have hτ2 : ContinuousAt (fun y : SpaceTime 3 => polarAngle y ^ 2) x :=
    (differentiableAt_coord (Sum.inr 1) x).continuousAt.pow 2
  have hA : ∀ᶠ y in nhds x, S.scale y ≠ 0 := by
    have h : ∀ᶠ y in nhds x, radialCoord y ^ 2 + polarAngle y ^ 2 ≠ 0 :=
      (hσ2.add hτ2).eventually_ne (by simpa [scale] using hx.2.1)
    filter_upwards [h] with y hy
    simpa [scale] using hy
  have hB : ∀ᶠ y in nhds x, S.axialScale y ≠ 0 := by
    have h : ∀ᶠ y in nhds x, radialCoord y ^ 2 * polarAngle y ^ 2 ≠ 0 :=
      (hσ2.mul hτ2).eventually_ne (by simpa [axialScale] using hx.2.2)
    filter_upwards [h] with y hy
    simpa [axialScale] using hy
  filter_upwards [hf, hA, hB] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Neighbourhood equality between the computed Christoffel symbols and the table. -/
lemma eventual_christoffel_eq (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (k i j : Fin 1 ⊕ Fin 3) :
    (fun y => S.toCoordinateMetric.christoffel y k i j) =ᶠ[nhds x]
      fun y => S.christoffel y k i j := by
  filter_upwards [eventually_regular S hx hcont,
    eventual_metricFn_diff S hd] with y hy hydiff
  exact christoffel_eq S y hy hydiff k i j

end ParabolicMetric

end Metrics.Parabolic

end GeneralRelativity
