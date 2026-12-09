/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Hyperbolic.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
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
`B² = a² cosh²μ sin²ν` differentiates as a product of the two.

## ii. Key results

- `HyperbolicMetric.deriv_cosh_sq`, `deriv_sin_sq` : the squared-hyperbolic and squared-circular
  derivatives, and their vanishing along the other coordinate.
- `HyperbolicMetric.deriv_gComp_tt_radial`, `deriv_gComp_rr_radial` : the static pair.
- `HyperbolicMetric.deriv_gComp_thetatheta_radial`, `deriv_gComp_thetatheta_polar` : the two
  derivatives of `A²`.
- `HyperbolicMetric.deriv_gComp_phiphi_radial`, `deriv_gComp_phiphi_polar` : the two derivatives
  of `B²`.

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
open scoped SpaceTime

namespace Metrics.Hyperbolic

namespace HyperbolicMetric

/-!

## A. The coordinate projections and the squared functions

-/

/-- The hyperboloidal radial coordinate `μ` is differentiable everywhere. -/
lemma differentiableAt_radialCoord (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => radialCoord y) x := by
  have h : (fun y : SpaceTime 3 => radialCoord y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- The hyperboloidal angular coordinate `ν` is differentiable everywhere. -/
lemma differentiableAt_polarAngle (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => polarAngle y) x := by
  have h : (fun y : SpaceTime 3 => polarAngle y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).differentiableAt

/-- `cosh²μ` is differentiable everywhere. -/
lemma differentiableAt_cosh_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x :=
  ((Real.differentiableAt_cosh.comp x (differentiableAt_radialCoord x))).pow 2

/-- `sin²ν` is differentiable everywhere. -/
lemma differentiableAt_sin_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
  ((Real.differentiableAt_sin.comp x (differentiableAt_polarAngle x))).pow 2

/-- `∂_μ cosh²μ = 2 cosh μ sinh μ`. -/
lemma deriv_cosh_sq (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x =
      2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) := by
  have h : HasDerivAt (fun s : ℝ => Real.cosh s ^ 2)
      (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)) (radialCoord x) := by
    have hd := (Real.hasDerivAt_cosh (radialCoord x)).pow 2
    convert hd using 1
    ring
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s ^ 2) _ (Sum.inr 0) x h (Sum.inr 0)

/-- `∂_ν cosh²μ = 0`. -/
lemma deriv_cosh_sq_polar (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => Real.cosh s ^ 2)
      (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)) (radialCoord x) := by
    have hd := (Real.hasDerivAt_cosh (radialCoord x)).pow 2
    convert hd using 1
    ring
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s ^ 2) _ (Sum.inr 0) x h
    (Sum.inr 1)
  have hne : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simpa [radialCoord, hne] using key

/-- `∂_ν sin²ν = 2 sin ν cos ν`. -/
lemma deriv_sin_sq (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x =
      2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) (polarAngle x) := by
    have hd := (Real.hasDerivAt_sin (polarAngle x)).pow 2
    convert hd using 1
    ring
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2) _ (Sum.inr 1) x h (Sum.inr 1)

/-- `∂_μ sin²ν = 0`. -/
lemma deriv_sin_sq_radial (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x = 0 := by
  have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) (polarAngle x) := by
    have hd := (Real.hasDerivAt_sin (polarAngle x)).pow 2
    convert hd using 1
    ring
  have key := SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2) _ (Sum.inr 1) x h
    (Sum.inr 0)
  have hne : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simpa [polarAngle, hne] using key

/-!

## B. The static pair

-/

/-- The derivative of `g_tt` along the radial coordinate. -/
lemma deriv_gComp_tt_radial (S : HyperbolicMetric) {x : SpaceTime 3} (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h (Sum.inr 0)

/-- The derivative of `g_μμ` along the radial coordinate. -/
lemma deriv_gComp_rr_radial (S : HyperbolicMetric) {x : SpaceTime 3}
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0) (Filter.Eventually.of_forall fun y => gComp_rr S y)]
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h (Sum.inr 0)

/-!

## C. The two scales

The angular scale is the difference `A² = a²(cosh²μ - sin²ν)`, so its `ν`-derivative carries the
sign of the minus in front of `sin²ν`.

-/

/-- `∂_μ A² = a²·2 cosh μ sinh μ`. -/
lemma deriv_gComp_thetatheta_radial (S : HyperbolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_thetatheta S y)]
  unfold scale
  rw [SpaceTime.deriv_const_mul_at
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2)
    (Sum.inr 0) (S.a ^ 2)
    ((differentiableAt_cosh_sq x).sub (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_sub_at (Sum.inr 0) (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  rw [deriv_cosh_sq, deriv_sin_sq_radial, sub_zero]

/-- `∂_ν A² = -a²·2 sin ν cos ν`. -/
lemma deriv_gComp_thetatheta_polar (S : HyperbolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (-(2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1)
    (Filter.Eventually.of_forall fun y => gComp_thetatheta S y)]
  unfold scale
  rw [SpaceTime.deriv_const_mul_at
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2)
    (Sum.inr 1) (S.a ^ 2)
    ((differentiableAt_cosh_sq x).sub (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_sub_at (Sum.inr 1) (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  rw [deriv_cosh_sq_polar, deriv_sin_sq, zero_sub]

/-- `∂_μ B² = a²·2 cosh μ sinh μ sin²ν`. -/
lemma deriv_gComp_phiphi_radial (S : HyperbolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  unfold axialScale
  rw [SpaceTime.deriv_const_mul_at
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)
    (Sum.inr 0) (S.a ^ 2) ((differentiableAt_cosh_sq x).mul (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_mul_at (Sum.inr 0) (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  rw [deriv_cosh_sq, deriv_sin_sq_radial]
  ring

/-- `∂_ν B² = a² cosh²μ·2 sin ν cos ν`. -/
lemma deriv_gComp_phiphi_polar (S : HyperbolicMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
        (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))) := by
  rw [SpaceTime.deriv_congr_nhds (Sum.inr 1)
    (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  unfold axialScale
  rw [SpaceTime.deriv_const_mul_at
    (f := fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)
    (Sum.inr 1) (S.a ^ 2) ((differentiableAt_cosh_sq x).mul (differentiableAt_sin_sq x))]
  rw [SpaceTime.deriv_mul_at (Sum.inr 1) (differentiableAt_cosh_sq x) (differentiableAt_sin_sq x)]
  rw [deriv_cosh_sq_polar, deriv_sin_sq]
  ring

/-!

## D. Direction-generic derivatives

The closed-form table of `Hyperbolic/Tables.lean` is proved by a case analysis over the index
triple, so it needs each of `-f(μ)`, `f(μ)⁻¹`, `a²(cosh²μ - sin²ν)` and `a² cosh²μ sin²ν`
differentiated in a generic direction, the result being supported on the coordinates the quantity
depends on.

-/

/-- `∂_μ cosh²μ` is `2 cosh μ sinh μ` radially and vanishes otherwise. -/
lemma deriv_cosh_sq_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x =
      2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.cosh s ^ 2)
      (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)) (radialCoord x) := by
    have hd := (Real.hasDerivAt_cosh (radialCoord x)).pow 2
    convert hd using 1
    ring
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.cosh s ^ 2) _ (Sum.inr 0) x h μ

/-- `∂_μ sin²ν` is `2 sin ν cos ν` along `ν` and vanishes otherwise. -/
lemma deriv_sin_sq_any (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x =
      2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
        (if μ = Sum.inr 1 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) (polarAngle x) := by
    have hd := (Real.hasDerivAt_sin (polarAngle x)).pow 2
    convert hd using 1
    ring
  simpa [polarAngle] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => Real.sin s ^ 2) _ (Sum.inr 1) x h μ

/-- `∂_μ (-f(μ))` is `-f'` radially and vanishes otherwise. -/
lemma deriv_neg_metricFn_any (S : HyperbolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h μ

/-- `∂_μ (-f(μ))` vanishes away from the radial direction. -/
lemma deriv_neg_metricFn_ne (S : HyperbolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (μ : Fin 1 ⊕ Fin 3)
    (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => -(S.metricFn (radialCoord y))) x = 0 := by
  rw [deriv_neg_metricFn_any S x hf μ]
  simp [hμ]

/-- `∂_μ (f(μ)⁻¹)` is `-f'/f²` radially and vanishes otherwise. -/
lemma deriv_inv_metricFn_any (S : HyperbolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h μ

/-- `∂_μ (f(μ)⁻¹)` vanishes away from the radial direction. -/
lemma deriv_inv_metricFn_ne (S : HyperbolicMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) (hμ : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (radialCoord y))⁻¹) x = 0 := by
  rw [deriv_inv_metricFn_any S x hf hf0 μ]
  simp [hμ]

/-- `∂_μ a²(cosh²μ - sin²ν)` along the two chart directions and zero otherwise. -/
lemma deriv_scale_any (S : HyperbolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x))
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (-(2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))
       else 0) := by
  change ∂_ μ (fun y : SpaceTime 3 =>
    S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2)) x = _
  have hcosh : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x := differentiableAt_cosh_sq x
  have hsin : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x := differentiableAt_sin_sq x
  rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
    (f := fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2) (hcosh.sub hsin)]
  rw [SpaceTime.deriv_sub_at μ hcosh hsin, deriv_cosh_sq_any x μ, deriv_sin_sq_any x μ]
  split_ifs <;> simp_all

/-- `∂_μ a²(cosh²μ - sin²ν)` vanishes away from the two chart directions. -/
lemma deriv_scale_ne (S : HyperbolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x = 0 := by
  rw [deriv_scale_any S x μ]
  simp [hξ, hη]

/-- `∂_μ a² cosh²μ sin²ν` along the two chart directions and zero otherwise. -/
lemma deriv_axialScale_any (S : HyperbolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x =
      (if μ = Sum.inr 0 then
        S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2)
       else if μ = Sum.inr 1 then
        S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
          (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))
       else 0) := by
  change ∂_ μ (fun y : SpaceTime 3 =>
    S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2)) x = _
  have hcosh : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.cosh (radialCoord y) ^ 2) x := differentiableAt_cosh_sq x
  have hsin : DifferentiableAt ℝ
      (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x := differentiableAt_sin_sq x
  rw [SpaceTime.deriv_const_mul_at (μ := μ) (c := S.a ^ 2)
    (f := fun y : SpaceTime 3 =>
      Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) (hcosh.mul hsin)]
  rw [SpaceTime.deriv_mul_at μ hcosh hsin, deriv_cosh_sq_any x μ, deriv_sin_sq_any x μ]
  split_ifs <;> simp_all

/-- `∂_μ a² cosh²μ sin²ν` vanishes away from the two chart directions. -/
lemma deriv_axialScale_ne (S : HyperbolicMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x = 0 := by
  rw [deriv_axialScale_any S x μ]
  simp [hξ, hη]

end HyperbolicMetric

end Metrics.Hyperbolic

end GeneralRelativity
