/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Hyperboloidal.Basic
public import Physlib.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Coordinate derivatives of the static hyperboloidal metric

The partial derivatives of the four nonvanishing hyperboloidal components, recorded along each
chart direction.

## i. Overview

The angular scale is the difference `A² = a²(cosh²μ - sin²ν)` where the prolate spheroidal chart has
the sum `a²(sinh²ξ + sin²η)`; that sign is what makes the coordinate surfaces oblate spheroids and
one-sheeted hyperboloids rather than prolate spheroids and two-sheeted ones. Its derivatives are
`∂_μ A² = a²·2 cosh μ sinh μ` and `∂_ν A² = -a²·2 sin ν cos ν`, and the axial scale
`B² = a² cosh²μ sin²ν` differentiates as a product of the two. The coordinate derivatives of
`cosh²μ` and `sin²ν` are the shared `Metrics.deriv_cosh_sq_coord` and
`Metrics.deriv_sin_sq_coord`.

## ii. Key results

- `HyperboloidalMetric.deriv_gComp_tt_radial`, `deriv_gComp_mumu_radial` : the static pair.
- `HyperboloidalMetric.deriv_gComp_nunu_radial`, `deriv_gComp_nunu_polar` : the two derivatives of
  `A²`.
- `HyperboloidalMetric.deriv_gComp_phiphi_radial`, `deriv_gComp_phiphi_polar` : the two derivatives
  of `B²`.
- `HyperboloidalMetric.deriv_neg_metricFn_any`, `deriv_inv_metricFn_any`, `deriv_scale_any`,
  `deriv_axialScale_any` : the direction-generic derivatives of the profile and the two scales.

## iii. Table of contents

- A. The coordinate projections and the squared functions
- B. The static pair
- C. The two scales
- D. Direction-generic derivatives

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Hyperboloidal

namespace HyperboloidalMetric

/-!

## A. The coordinate projections and the squared functions

-/

/-- `cosh²μ` is differentiable everywhere. -/
lemma differentiableAt_cosh_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x :=
  ((Real.differentiableAt_cosh.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))).pow 2

/-- `sin²ν` is differentiable everywhere. -/
lemma differentiableAt_sin_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
  ((Real.differentiableAt_sin.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x))).pow 2


/-!

## B. The static pair

-/

/-- The derivative of `g_tt` along the radial coordinate. -/
lemma deriv_gComp_tt_radial (S : HyperboloidalMetric) {x : SpaceTime 3} (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord_of_hasDerivAt (Sum.inr 0) (Sum.inr 0) h

/-- The derivative of `g_μμ` along the radial coordinate. -/
lemma deriv_gComp_mumu_radial (S : HyperboloidalMetric) {x : SpaceTime 3}
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_mumu S y)]
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord_of_hasDerivAt (Sum.inr 0) (Sum.inr 0) h

/-!

## C. The two scales

The angular scale is the difference `A² = a²(cosh²μ - sin²ν)`, so its `ν`-derivative carries the
sign of the minus in front of `sin²ν`.

-/

/-- `∂_μ A² = a²·2 cosh μ sinh μ`. -/
lemma deriv_gComp_nunu_radial (S : HyperboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_nunu S y)]
  rw [show S.scale = fun y => S.a ^ 2 *
      (Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul_apply
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2)
    (Sum.inr 0) (S.a ^ 2)
    ((differentiableAt_cosh_sq x).sub (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_sub_apply (Sum.inr 0)
    (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  simp [deriv_cosh_sq_coord, deriv_sin_sq_coord, radialCoord, polarAngle]

/-- `∂_ν A² = -a²·2 sin ν cos ν`. -/
lemma deriv_gComp_nunu_polar (S : HyperboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (-(2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
    (Filter.Eventually.of_forall fun y => gComp_nunu S y)]
  rw [show S.scale = fun y => S.a ^ 2 *
      (Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul_apply
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2)
    (Sum.inr 1) (S.a ^ 2)
    ((differentiableAt_cosh_sq x).sub (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_sub_apply (Sum.inr 1)
    (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  simp [deriv_cosh_sq_coord, deriv_sin_sq_coord, radialCoord, polarAngle]

/-- `∂_μ B² = a²·2 cosh μ sinh μ sin²ν`. -/
lemma deriv_gComp_phiphi_radial (S : HyperboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  rw [show S.axialScale = fun y => S.a ^ 2 *
      (Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul_apply
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)
    (Sum.inr 0) (S.a ^ 2) ((differentiableAt_cosh_sq x).mul (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_mul_apply (Sum.inr 0)
    (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  simp [deriv_cosh_sq_coord, deriv_sin_sq_coord, radialCoord, polarAngle]

/-- `∂_ν B² = a² cosh²μ·2 sin ν cos ν`. -/
lemma deriv_gComp_phiphi_polar (S : HyperboloidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
        (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
    (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  rw [show S.axialScale = fun y => S.a ^ 2 *
      (Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul_apply
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)
    (Sum.inr 1) (S.a ^ 2) ((differentiableAt_cosh_sq x).mul (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_mul_apply (Sum.inr 1)
    (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  simp [deriv_cosh_sq_coord, deriv_sin_sq_coord, radialCoord, polarAngle]

/-!

## D. Direction-generic derivatives

The closed-form table of `Hyperboloidal/Tables.lean` is proved by a case analysis over the index
triple, so it needs each of `-f(μ)`, `f(μ)⁻¹`, `a²(cosh²μ - sin²ν)` and `a² cosh²μ sin²ν`
differentiated in a generic direction, the result being supported on the coordinates the quantity
depends on.

-/

/-- `∂_μ (-f(μ))` is `-f'` radially and vanishes otherwise. -/
lemma deriv_neg_metricFn_any (S : HyperboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) h

/-- `∂_μ (-f(μ))` vanishes away from the radial direction. -/
lemma deriv_neg_metricFn_ne (S : HyperboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  rw [deriv_neg_metricFn_any S x hf μ]
  simp [hμ]

/-- `∂_μ (f(μ)⁻¹)` is `-f'/f²` radially and vanishes otherwise. -/
lemma deriv_inv_metricFn_any (S : HyperboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) h

/-- `∂_μ (f(μ)⁻¹)` vanishes away from the radial direction. -/
lemma deriv_inv_metricFn_ne (S : HyperboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  rw [deriv_inv_metricFn_any S x hf hf0 μ]
  simp [hμ]

/-- The spacetime partial derivative of the scale `a²(cosh²μ - sin²ν)` is
`2a² cosh μ sinh μ` along `μ`, `-2a² sin ν cos ν` along `ν`, and zero elsewhere. -/
lemma deriv_scale_any (S : HyperboloidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x))
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (-(2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))
       else 0) := by
  rw [show S.scale = fun y => S.a ^ 2 *
      (Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2) from rfl]
  have hcosh : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x := differentiableAt_cosh_sq x
  have hsin : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x := differentiableAt_sin_sq x
  rw [SpaceTime.deriv_const_mul_apply (μ := μ) (c := S.a ^ 2)
    (f := fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2) (hcosh.sub hsin)]
  rw [SpaceTime.deriv_sub_apply μ hcosh hsin]
  simp only [radialCoord, polarAngle, deriv_cosh_sq_coord, deriv_sin_sq_coord]
  split_ifs <;> simp_all

/-- `∂_μ a²(cosh²μ - sin²ν)` vanishes away from the two chart directions. -/
lemma deriv_scale_ne (S : HyperboloidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x = 0 := by
  rw [deriv_scale_any S x μ]
  simp [hξ, hη]

/-- The spacetime partial derivative of the axial scale `a² cosh²μ sin²ν` is
`2a² cosh μ sinh μ sin²ν` along `μ`, `2a² cosh²μ sin ν cos ν` along `ν`, and zero elsewhere. -/
lemma deriv_axialScale_any (S : HyperboloidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2)
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
          (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))
       else 0) := by
  rw [show S.axialScale = fun y => S.a ^ 2 *
      (Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) from rfl]
  have hcosh : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x := differentiableAt_cosh_sq x
  have hsin : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x := differentiableAt_sin_sq x
  rw [SpaceTime.deriv_const_mul_apply (μ := μ) (c := S.a ^ 2)
    (f := fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) (hcosh.mul hsin)]
  rw [SpaceTime.deriv_mul_apply μ hcosh hsin]
  simp only [radialCoord, polarAngle, deriv_cosh_sq_coord, deriv_sin_sq_coord]
  split_ifs <;> simp_all

/-- `∂_μ a² cosh²μ sin²ν` vanishes away from the two chart directions. -/
lemma deriv_axialScale_ne (S : HyperboloidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x = 0 := by
  rw [deriv_axialScale_any S x μ]
  simp [hξ, hη]

end HyperboloidalMetric

end Metrics.Hyperboloidal

end GeneralRelativity
