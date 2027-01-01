/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Coordinates
public import Physlib.SpaceAndTime.SpaceTime.Derivatives

/-!

# Derivatives of the metric components of the static spheroidal chart

The derivatives of `g_tt`, `g_ξξ`, `g_ηη` and `g_φφ` along the chart coordinates.

## i. Overview

Each component of the chart is built from the profile `f(ξ)` and one of the two scales, so its
derivative is supported on the direction the factor depends on: the radial components only along
`ξ`, the angular ones along both coordinates. The derivatives of the coordinates themselves, of the
profile and of the two scales live one layer below, in `Spheroidal/Coordinates.lean`, and are used
here as they are stated there.

## ii. Key results

- `SpheroidalMetric.deriv_gComp_tt`, `deriv_gComp_xixi`, `deriv_gComp_etaeta`,
  `deriv_gComp_phiphi` : the derivative of each component, with the Kronecker symbol left in place.
- `SpheroidalMetric.deriv_gComp_tt_radial`, `deriv_gComp_xixi_radial`,
  `deriv_gComp_etaeta_radial`, `deriv_gComp_etaeta_polar`, `deriv_gComp_phiphi_radial`,
  `deriv_gComp_phiphi_polar` : the same with the direction fixed.
- `SpheroidalMetric.contDiffAt_two_gComp` : the components are twice continuously differentiable on
  the regular chart.

## iii. Table of contents

- A. Derivatives of the metric components
- B. Directional derivatives of the components
- C. Twice continuously differentiable components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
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

variable {x : SpaceTime 3}

/-!

## A. Derivatives of the metric components

Each component depends on `ξ` through the profile or through `sinh²ξ`, and the angular components
depend on `η` through `sin²η`, so each derivative is supported on the corresponding direction.

-/

/-- The derivative of the time-time component `-f(ξ)`. -/
lemma deriv_gComp_tt (S : SpheroidalMetric) (i : Fin 1) (μ : Fin 1 ⊕ Fin 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (radialCoord x)))
      (radialCoord x) := hf.hasDerivAt.neg
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  simpa [radialCoord, neg_mul] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => -(S.metricFn s)) _ (Sum.inr 0) x h μ

/-- The derivative of the radial component `f(ξ)⁻¹`. -/
lemma deriv_gComp_xixi (S : SpheroidalMetric) (μ : Fin 1 ⊕ Fin 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2) (radialCoord x) :=
    hf.hasDerivAt.inv hf0
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall fun y => gComp_xixi S y)]
  simpa [radialCoord] using
    SpaceTime.deriv_comp_coord (fun s : ℝ => (S.metricFn s)⁻¹) _ (Sum.inr 0) x h μ

/-- The derivative of the angular component `a²(sinh²ξ + sin²η)`. -/
lemma deriv_gComp_etaeta (S : SpheroidalMetric) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          (if μ = Sum.inr 0 then 1 else 0) +
        2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
          (if μ = Sum.inr 1 then 1 else 0)) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    ((Real.differentiableAt_sinh.comp x
      (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    ((Real.differentiableAt_sin.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x))).pow 2
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall fun y => gComp_etaeta S y)]
  rw [show S.scale = fun y => S.a ^ 2 *
      (Real.sinh (radialCoord y) ^ 2 + Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul (f := fun y => Real.sinh (radialCoord y) ^ 2 +
    Real.sin (polarAngle y) ^ 2) μ (S.a ^ 2) (hsinh.add hsin)]
  congr 1
  rw [SpaceTime.deriv_add_apply μ hsinh hsin]
  simp only [deriv_sinh_sq_coord, deriv_sin_sq_coord, radialCoord, polarAngle]

/-- The derivative of the axial component `a² sinh²ξ sin²η`. -/
lemma deriv_gComp_phiphi (S : SpheroidalMetric) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 *
        ((2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
            (if μ = Sum.inr 0 then 1 else 0)) * Real.sin (polarAngle x) ^ 2 +
          Real.sinh (radialCoord x) ^ 2 *
            (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
              (if μ = Sum.inr 1 then 1 else 0))) := by
  have hsinh : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sinh (radialCoord y) ^ 2) x :=
    ((Real.differentiableAt_sinh.comp x
      (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x))).pow 2
  have hsin : DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polarAngle y) ^ 2) x :=
    ((Real.differentiableAt_sin.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x))).pow 2
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall fun y => gComp_phiphi S y)]
  rw [show S.axialScale = fun y => S.a ^ 2 *
      (Real.sinh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) from rfl]
  rw [SpaceTime.deriv_const_mul (f := fun y => Real.sinh (radialCoord y) ^ 2 *
    Real.sin (polarAngle y) ^ 2) μ (S.a ^ 2) (hsinh.mul hsin)]
  congr 1
  rw [SpaceTime.deriv_mul_apply μ hsinh hsin]
  simp only [deriv_sinh_sq_coord, deriv_sin_sq_coord, radialCoord, polarAngle]

/-!

## B. Directional derivatives of the components

The Christoffel symbols are built from named directions, so the derivatives are also recorded with
the direction fixed: along `ξ` for the components the radial coordinate drives, along `η` for the
ones the angular coordinate drives. These are the forms the symbols and the curvature components are
rewritten with, and having no Kronecker symbol left in them removes every `if` from those proofs.

-/

/-- The derivative of `g_tt` along the radial coordinate. -/
lemma deriv_gComp_tt_radial (S : SpheroidalMetric) {x : SpaceTime 3} (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (radialCoord x)) := by
  rw [deriv_gComp_tt (x := x) S i (Sum.inr 0) hf]
  simp only [ite_true, mul_one]

/-- The derivative of `g_ξξ` along the radial coordinate. -/
lemma deriv_gComp_xixi_radial (S : SpheroidalMetric) {x : SpaceTime 3}
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (radialCoord x)) / (S.metricFn (radialCoord x)) ^ 2 := by
  rw [deriv_gComp_xixi (x := x) S (Sum.inr 0) hf hf0]
  simp only [ite_true, mul_one]

/-- The derivative of `g_ηη = a²(sinh²ξ + sin²η)` along the radial coordinate. -/
lemma deriv_gComp_etaeta_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) := by
  rw [deriv_gComp_etaeta (x := x) S (Sum.inr 0)]
  have h : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simp only [h, ite_true, ite_false, mul_one, mul_zero, add_zero]

/-- The derivative of `g_ηη = a²(sinh²ξ + sin²η)` along the angular coordinate. -/
lemma deriv_gComp_etaeta_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)) := by
  rw [deriv_gComp_etaeta (x := x) S (Sum.inr 1)]
  have h : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simp only [h, ite_false, ite_true, mul_one, mul_zero, zero_add]

/-- The derivative of `g_φφ = a² sinh²ξ sin²η` along the radial coordinate. -/
lemma deriv_gComp_phiphi_radial (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) := by
  rw [deriv_gComp_phiphi (x := x) S (Sum.inr 0)]
  have h : ((Sum.inr 0 : Fin 1 ⊕ Fin 3) = Sum.inr 1) = False := by simp
  simp only [h, ite_true, ite_false, mul_one, mul_zero, add_zero]

/-- The derivative of `g_φφ = a² sinh²ξ sin²η` along the angular coordinate. -/
lemma deriv_gComp_phiphi_polar (S : SpheroidalMetric) (x : SpaceTime 3) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * (2 * Real.sin (polarAngle x) *
        Real.cos (polarAngle x))) := by
  rw [deriv_gComp_phiphi (x := x) S (Sum.inr 1)]
  have h : ((Sum.inr 1 : Fin 1 ⊕ Fin 3) = Sum.inr 0) = False := by simp
  simp only [h, ite_false, ite_true, mul_one, mul_zero]
  ring

/-!

## C. Twice continuously differentiable components

The curvature components differentiate `g` twice, so the components are recorded as `C²` on the
regular chart. The two scales this rests on are `C²` in `Spheroidal/Coordinates.lean`.

-/

/-- The covariant metric components are `C²` at a regular point whose profile is. -/
lemma contDiffAt_two_gComp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.gComp y i j) x := by
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x := by
    simpa only [radialCoord] using contDiffAt_two_comp_coord S.metricFn x (Sum.inr 0) hc2
  have hscale : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x :=
    contDiffAt_two_scale S x
  have haxial : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x :=
    contDiffAt_two_axialScale S x
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inl, Sum.elim_inr,
      reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | exact contDiffAt_const
      | exact hf.neg
      | exact hf.inv hx.1
      | exact hscale
      | exact haxial

end SpheroidalMetric

end Spheroidal

end Metrics

end GeneralRelativity
