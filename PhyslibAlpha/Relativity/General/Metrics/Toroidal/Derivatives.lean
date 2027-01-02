/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Derivatives of the metric components of the static toroidal metric

The partial derivatives `∂_μ g_{νρ}` of the four nonvanishing toroidal components, as the API the
Christoffel symbols of the chart are built from.

## i. Overview

The derivatives of the chart's coordinates and of its two scales are the subject of
`Toroidal/Coordinates.lean`; what is left, and what the Christoffel symbols consume, is the
derivative of the metric components themselves.

The two static components depend on the profile `f(ξ)` alone, so their nonvanishing derivative is
the derivative of a one-variable function read through `ξ`, while the two angular components are
the scales themselves and inherit the two-direction derivatives of that file.

Section A records the component derivatives, section B the same statements in a single
direction-generic form, with the Kronecker delta of the direction written out, which is what the
closed-form Christoffel table consumes, and section C the twice differentiability that the algebraic
symmetries of the curvature ask for.

## ii. Key results

- `ToroidalMetric.deriv_gComp_xixi_xi`, `deriv_gComp_tt_xi` : the radial derivatives of the static
  pair, `∂_ξ f⁻¹ = -f'/f²` and `∂_ξ (-f) = -f'`; `deriv_gComp_xixi_ne`, `deriv_gComp_tt_ne` their
  vanishing derivative in every other direction.
- `ToroidalMetric.deriv_gComp_etaeta_xi`, `deriv_gComp_etaeta_eta`, `deriv_gComp_phiphi_xi`,
  `deriv_gComp_phiphi_eta` : the same four statements for the metric components `g_ηη` and `g_φφ`,
  in the form the Christoffel symbols consume them.
- `ToroidalMetric.deriv_gComp_zero` : an off-diagonal component has vanishing derivative.
- `ToroidalMetric.deriv_metricFn_neg`, `deriv_inv_metricFn`, `deriv_scale_any`,
  `deriv_axialScale_any`, `deriv_metricFn_any` : the component derivatives in a single
  direction-generic form, with the Kronecker delta of the direction written out, which is what the
  closed-form Christoffel table consumes.
- `ToroidalMetric.contDiffAt_two_gComp` : the covariant components are `C²` at a regular point whose
  radial profile is, so the algebraic symmetries of the curvature apply there.

## iii. Table of contents

- A. Metric components
- B. Direction-generic component derivatives
- C. Twice continuously differentiable components

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. Metric components

The scale derivatives restated on the metric components themselves, together with the vanishing of
the off-diagonal derivatives. The Christoffel symbols are written against this form.

-/

/-- `∂_μ g_tt = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_gComp_tt_ne (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (μ : Fin 1 ⊕ Fin 3) (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have hderiv : HasDerivAt (fun s : ℝ => -(S.metricFn s))
      (-(deriv S.metricFn (xiCoord x))) (xiCoord x) := hf.hasDerivAt.neg
  have hcomp := SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) hderiv
  simp only [h] at hcomp
  simpa [xiCoord] using hcomp

/-- `∂_μ g_ξξ = 0` for any direction `μ` other than `ξ`. -/
lemma deriv_gComp_xixi_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) (hf0 : S.metricFn (xiCoord x) ≠ 0)
    (h : μ ≠ Sum.inr 0) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x = 0 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq μ (Filter.Eventually.of_forall fun y => gComp_xixi S y)]
  have hderiv : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (xiCoord x)) / (S.metricFn (xiCoord x)) ^ 2) (xiCoord x) :=
    hf.hasDerivAt.inv hf0
  have hcomp := SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) hderiv
  simp only [h] at hcomp
  simpa [xiCoord] using hcomp

/-- `∂_ξ g_ξξ = -f'/f²`. -/
lemma deriv_gComp_xixi_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf0 : S.metricFn (xiCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 0) (Sum.inr 0)) x =
      -(deriv S.metricFn (xiCoord x)) / (S.metricFn (xiCoord x)) ^ 2 := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_xixi S y)]
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (xiCoord x)) / (S.metricFn (xiCoord x)) ^ 2) (xiCoord x) :=
    hf.hasDerivAt.inv hf0
  simpa [xiCoord] using
    SpaceTime.deriv_comp_coord_of_hasDerivAt (Sum.inr 0) (Sum.inr 0) h

/-- `∂_ξ g_tt = -f'`. -/
lemma deriv_gComp_tt_xi (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inl i) (Sum.inl i)) x =
      -(deriv S.metricFn (xiCoord x)) := by
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 0)
    (Filter.Eventually.of_forall fun y => gComp_tt S y i)]
  have h : HasDerivAt (fun s : ℝ => -(S.metricFn s)) (-(deriv S.metricFn (xiCoord x)))
      (xiCoord x) := hf.hasDerivAt.neg
  simpa [xiCoord] using
    SpaceTime.deriv_comp_coord_of_hasDerivAt (Sum.inr 0) (Sum.inr 0) h

/-- `∂_μ g_ηη = 0` for any direction `μ` other than `ξ` and `η`. -/
lemma deriv_gComp_etaeta_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x = 0 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) = fun y => S.scale y := by
    funext y
    simp [gComp, StaticDiagonal.gComp, components, spatialDiag]
  rw [h]
  exact deriv_scale_ne S x μ hD hξ hη

/-- `∂_μ g_φφ = 0` for any direction `μ` other than `ξ` and `η`. -/
lemma deriv_gComp_phiphi_ne (S : ToroidalMetric) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0)
    (hξ : μ ≠ Sum.inr 0) (hη : μ ≠ Sum.inr 1) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x = 0 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) =
      fun y => S.axialScale y := by
    funext y
    simp [gComp, StaticDiagonal.gComp, components, spatialDiag]
  rw [h]
  exact deriv_axialScale_ne S x μ hD hξ hη

/-- `∂_ξ g_ηη = -2a² sinh ξ/D³`. -/
lemma deriv_gComp_etaeta_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      -(2 * S.a ^ 2 * Real.sinh (xiCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) =
      fun y => S.scale y := by
    funext y
    simp [gComp, StaticDiagonal.gComp, components, spatialDiag]
  rw [h]
  exact deriv_scale_xi S x hD

/-- `∂_η g_ηη = -2a² sin η/D³`. -/
lemma deriv_gComp_etaeta_eta (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) x =
      -(2 * S.a ^ 2 * Real.sin (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 1) (Sum.inr 1)) =
      fun y => S.scale y := by
    funext y
    simp [gComp, StaticDiagonal.gComp, components, spatialDiag]
  rw [h]
  exact deriv_scale_eta S x hD

/-- `∂_ξ g_φφ = 2a² sinh ξ(1 - cosh ξ cos η)/D³`. -/
lemma deriv_gComp_phiphi_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 0) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      2 * S.a ^ 2 * Real.sinh (xiCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) =
      fun y => S.axialScale y := by
    funext y
    simp [gComp, StaticDiagonal.gComp, components, spatialDiag]
  rw [h]
  exact deriv_axialScale_xi S x hD

/-- `∂_η g_φφ = -2a² sinh²ξ sin η/D³`. -/
lemma deriv_gComp_phiphi_eta (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    ∂_ (Sum.inr 1) (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) x =
      -(2 * S.a ^ 2 * Real.sinh (xiCoord x) ^ 2 * Real.sin (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  have h : (fun y : SpaceTime 3 => S.gComp y (Sum.inr 2) (Sum.inr 2)) =
      fun y => S.axialScale y := by
    funext y
    simp [gComp, StaticDiagonal.gComp, components, spatialDiag]
  rw [h]
  exact deriv_axialScale_eta S x hD

/-- An off-diagonal metric component is identically zero, so its derivative vanishes. -/
lemma deriv_gComp_zero (S : ToroidalMetric) (x : SpaceTime 3)
    (μ α β : Fin 1 ⊕ Fin 3) (h : α ≠ β) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y α β) x = 0 := by
  have hf : (fun y : SpaceTime 3 => S.gComp y α β) = fun _ => 0 := by
    funext y
    simp [gComp, StaticDiagonal.gComp, h]
  rw [hf]
  exact SpaceTime.deriv_const_apply μ 0 x

/-!

## B. Direction-generic component derivatives

After the component functions are unfolded, `g_tt` is `-f ∘ ξ` and `g_ξξ` is `(f ∘ ξ)⁻¹`, and the
two scales stay opaque. The Christoffel table needs the derivative of each of these in an arbitrary
direction, with the direction dependence written out as a Kronecker delta; that is the form the
entries of the table are read off from.

-/

/-- `∂_μ (-f ∘ ξ) = -f'` in the radial direction and zero otherwise. -/
lemma deriv_metricFn_neg (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => -S.metricFn (xiCoord y)) x =
      -(deriv S.metricFn (xiCoord x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => -S.metricFn s) (-(deriv S.metricFn (xiCoord x)))
      (xiCoord x) := hf.hasDerivAt.neg
  have := SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) h
  by_cases hμ : μ = Sum.inr 0 <;> simpa [xiCoord, hμ] using this

/-- `∂_μ (f ∘ ξ)⁻¹ = -f'/f²` in the radial direction and zero otherwise. -/
lemma deriv_inv_metricFn (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) (hf0 : S.metricFn (xiCoord x) ≠ 0)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => (S.metricFn (xiCoord y))⁻¹) x =
      (-(deriv S.metricFn (xiCoord x)) / (S.metricFn (xiCoord x)) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  have h : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-(deriv S.metricFn (xiCoord x)) / (S.metricFn (xiCoord x)) ^ 2) (xiCoord x) :=
    hf.hasDerivAt.inv hf0
  have := SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) h
  by_cases hμ : μ = Sum.inr 0 <;> simpa [xiCoord, hμ] using this

/-- The spacetime partial derivative of the scale `a²/D²`, where `D = cosh ξ - cos η`, is
`-2a² sinh ξ/D³` along `ξ`, `-2a² sin η/D³` along `η`, and zero elsewhere. -/
lemma deriv_scale_any (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.scale y) x =
      (if μ = Sum.inr 0 then
        -(2 * S.a ^ 2 * Real.sinh (xiCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3
       else if μ = Sum.inr 1 then
        -(2 * S.a ^ 2 * Real.sin (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3
       else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_scale_xi S x hD
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_scale_eta S x hD
    · simp only [hξ, hη]
      exact deriv_scale_ne S x μ hD hξ hη

/-- The spacetime partial derivative of the axial scale `a² sinh²ξ/D²`, where
`D = cosh ξ - cos η`, is `2a² sinh ξ(1 - cosh ξ cos η)/D³` along `ξ`,
`-2a² sinh²ξ sin η/D³` along `η`, and zero elsewhere. -/
lemma deriv_axialScale_any (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.axialScale y) x =
      (if μ = Sum.inr 0 then
        2 * S.a ^ 2 * Real.sinh (xiCoord x) *
            (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3
       else if μ = Sum.inr 1 then
        -(2 * S.a ^ 2 * Real.sinh (xiCoord x) ^ 2 * Real.sin (etaCoord x)) /
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3
       else 0) := by
  by_cases hξ : μ = Sum.inr 0
  · subst hξ
    simpa using deriv_axialScale_xi S x hD
  · by_cases hη : μ = Sum.inr 1
    · subst hη
      simp only [hξ]
      simpa using deriv_axialScale_eta S x hD
    · simp only [hξ, hη]
      exact deriv_axialScale_ne S x μ hD hξ hη

/-- `∂_μ (f ∘ ξ) = f'` in the radial direction and zero otherwise. -/
lemma deriv_metricFn_any (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y : SpaceTime 3 => S.metricFn (xiCoord y)) x =
      deriv S.metricFn (xiCoord x) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h := SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) hf.hasDerivAt
  simpa [xiCoord] using h

/-!

## C. Twice continuously differentiable components

The covariant Riemann curvature of a `C²` metric obeys its algebraic symmetries, so the
Kretschmann scalar of the chart needs the metric components to be `C²`.

-/

/-- The conformal factor `D = cosh ξ - cos η` is `C²`. -/
lemma contDiffAt_two_conformal (x : SpaceTime 3) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => conformal y) x := by
  have hc : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.cosh (xiCoord y)) x :=
    Real.contDiff_cosh.contDiffAt.comp x (Lorentz.Vector.coord_contDiffAt (n := 2) (Sum.inr 0) x)
  have hs : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.cos (etaCoord y)) x :=
    Real.contDiff_cos.contDiffAt.comp x (Lorentz.Vector.coord_contDiffAt (n := 2) (Sum.inr 1) x)
  simpa only [conformal] using hc.sub hs

/-- A `C²` profile read through the radial coordinate is `C²`. -/
lemma contDiffAt_two_metricFn_xi (S : ToroidalMetric) (x : SpaceTime 3)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (xiCoord x)) :
    ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (xiCoord y)) x :=
  hc2.comp x (Lorentz.Vector.coord_contDiffAt (n := 2) (Sum.inr 0) x)

/-- The covariant metric components are `C²` at a regular point whose profile is. -/
lemma contDiffAt_two_gComp (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (xiCoord x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.gComp y i j) x := by
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (xiCoord y)) x :=
    contDiffAt_two_metricFn_xi S x hc2
  have hsinh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sinh (xiCoord y)) x :=
    Real.contDiff_sinh.contDiffAt.comp x (Lorentz.Vector.coord_contDiffAt (n := 2) (Sum.inr 0) x)
  have hD : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => conformal y) x :=
    contDiffAt_two_conformal x
  have hD2 : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => (conformal y) ^ 2) x := hD.pow 2
  have hD2ne : (conformal x) ^ 2 ≠ 0 := pow_ne_zero 2 (conformal_ne_zero S hx)
  have hscale : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x := by
    have h : (fun y : SpaceTime 3 => S.scale y) =
        fun y => S.a ^ 2 * ((conformal y) ^ 2)⁻¹ := rfl
    rw [h]
    exact ContDiffAt.mul contDiffAt_const ((hD2).inv hD2ne)
  have haxial : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x := by
    have h : (fun y : SpaceTime 3 => S.axialScale y) =
        fun y => S.a ^ 2 * Real.sinh (xiCoord y) ^ 2 * ((conformal y) ^ 2)⁻¹ := rfl
    rw [h]
    exact ContDiffAt.mul (ContDiffAt.mul contDiffAt_const (hsinh.pow 2)) (hD2.inv hD2ne)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inl,
      Sum.elim_inr, reduceIte, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | exact contDiffAt_const
      | exact hf.neg
      | exact hf.inv hx.1
      | exact hscale
      | exact haxial

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
