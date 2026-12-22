/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.Metrics.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.ChristoffelTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Ricci curvature of the static toroidal metric

The Ricci tensor of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² + a² sinh²ξ D⁻² dφ²`, with
`D = cosh ξ - cos η`.

## i. Overview

The Ricci tensor is the trace `Ric_{σν} = ∑ ρ, R^ρ_{σρν}` of the coordinate Riemann tensor, so each
component combines two derivatives of the connection with a contraction of connection products. The
connection is the table `christoffel`, whose derivatives are recorded in
`Toroidal/ChristoffelDeriv.lean` for an arbitrary direction; a component is therefore evaluated by
rewriting every derivative in the trace with the closed form of its symbol, expanding the three
profile derivatives, clearing denominators and normalizing the resulting polynomial in `cosh ξ`,
`sinh ξ`, `cos η`, `sin η` and `D`.

Unlike the charts whose two scales are products of one-variable factors, the toroidal chart is not
diagonal in its Ricci tensor: `Ric_{ξη}` does not vanish, because the conformal factor `D` couples
the two coordinates. The time-space pairs `(t, ξ)`, `(t, η)` and `(t, φ)`, by contrast, do vanish,
as they must in a static chart, and so do `(ξ, φ)` and `(η, φ)`.

## ii. Key results

- `ToroidalMetric.ricci_tt`, `ricci_xixi`, `ricci_etaeta`, `ricci_phiphi` : the four diagonal
  components.
- `ToroidalMetric.ricci_xieta`, `ricci_etaxi` : the two nonvanishing off-diagonal components.
- `ToroidalMetric.ricciComp_eq_zero_of_ne` : every other off-diagonal component vanishes.
- `ToroidalMetric.ricciScalar_eq` : the Ricci scalar, the trace against the inverse metric.

## iii. Table of contents

- A. The diagonal components
- B. The off-diagonal components
- C. The Ricci scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-- `sinh²ξ = cosh²ξ - 1`, in the form in which the components are normalized. -/
lemma tor_sinh_sq (z : ℝ) : Real.sinh z ^ 2 = Real.cosh z ^ 2 - 1 := by
  linarith [Real.cosh_sq_sub_sinh_sq z]

/-- `sin²η = 1 - cos²η`, in the form in which the components are normalized. -/
lemma tor_sin_sq (z : ℝ) : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq z]

/-- The cube of `sinh`, reduced to the first power. -/
lemma tor_sinh_cu (z : ℝ) : Real.sinh z ^ 3 = Real.sinh z * (Real.cosh z ^ 2 - 1) := by
  calc Real.sinh z ^ 3 = Real.sinh z * Real.sinh z ^ 2 := by ring
    _ = Real.sinh z * (Real.cosh z ^ 2 - 1) := by rw [tor_sinh_sq]

/-- The cube of `sin`, reduced to the first power. -/
lemma tor_sin_cu (z : ℝ) : Real.sin z ^ 3 = Real.sin z * (1 - Real.cos z ^ 2) := by
  calc Real.sin z ^ 3 = Real.sin z * Real.sin z ^ 2 := by ring
    _ = Real.sin z * (1 - Real.cos z ^ 2) := by rw [tor_sin_sq]

/-- The fourth power of `sinh`, reduced to the second power of `cosh`. -/
lemma tor_sinh_four (z : ℝ) : Real.sinh z ^ 4 = (Real.cosh z ^ 2 - 1) ^ 2 := by
  calc Real.sinh z ^ 4 = (Real.sinh z ^ 2) ^ 2 := by ring
    _ = (Real.cosh z ^ 2 - 1) ^ 2 := by rw [tor_sinh_sq]

/-- The fourth power of `sin`, reduced to the second power of `cos`. -/
lemma tor_sin_four (z : ℝ) : Real.sin z ^ 4 = (1 - Real.cos z ^ 2) ^ 2 := by
  calc Real.sin z ^ 4 = (Real.sin z ^ 2) ^ 2 := by ring
    _ = (1 - Real.cos z ^ 2) ^ 2 := by rw [tor_sin_sq]

/-!

## A. The diagonal components

-/

/-- The time-time component,
`Ric_{tt} = f (D sinh ξ f'' - (cosh ξ cos η + sinh²ξ - 1) f')/(2 D sinh ξ)`. -/
lemma ricci_tt (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inl 0) =
      S.metricFn (xiCoord x) *
        (conformal x * Real.sinh (xiCoord x) *
            deriv (deriv S.metricFn) (xiCoord x) -
          (Real.cosh (xiCoord x) * Real.cos (etaCoord x) +
              Real.sinh (xiCoord x) ^ 2 - 1) *
            deriv S.metricFn (xiCoord x)) /
        (2 * conformal x * Real.sinh (xiCoord x)) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_xitt_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  rw [Metrics.deriv_metricFn_mul_derivFn_div_two S.metricFn (xiCoord x) hf hf']
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf

/-- The radial component, in the combination of profile and chart coordinates that the trace
produces. -/
lemma ricci_xixi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 0) =
      -(2 * Real.cosh (xiCoord x) ^ 2 * conformal x * Real.cos (etaCoord x) *
            S.metricFn (xiCoord x) +
          2 * Real.cosh (xiCoord x) ^ 2 * Real.cos (etaCoord x) ^ 2 *
              S.metricFn (xiCoord x) -
          Real.cosh (xiCoord x) * conformal x * Real.cos (etaCoord x) *
              Real.sinh (xiCoord x) * deriv S.metricFn (xiCoord x) -
          2 * Real.cosh (xiCoord x) * conformal x * Real.sinh (xiCoord x) ^ 2 *
              S.metricFn (xiCoord x) -
          2 * Real.cosh (xiCoord x) * conformal x * S.metricFn (xiCoord x) +
          2 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
              Real.sinh (xiCoord x) ^ 2 * S.metricFn (xiCoord x) -
          4 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
              S.metricFn (xiCoord x) +
          conformal x ^ 2 * Real.sinh (xiCoord x) ^ 2 *
              deriv (deriv S.metricFn) (xiCoord x) -
          2 * conformal x * Real.cos (etaCoord x) * Real.sinh (xiCoord x) ^ 2 *
              S.metricFn (xiCoord x) -
          conformal x * Real.sinh (xiCoord x) ^ 3 * deriv S.metricFn (xiCoord x) +
          conformal x * Real.sinh (xiCoord x) * deriv S.metricFn (xiCoord x) +
          4 * Real.sinh (xiCoord x) ^ 4 * S.metricFn (xiCoord x) -
          2 * Real.sinh (xiCoord x) ^ 2 * S.metricFn (xiCoord x) +
          2 * S.metricFn (xiCoord x)) /
        (2 * conformal x ^ 2 * Real.sinh (xiCoord x) ^ 2 *
          S.metricFn (xiCoord x)) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_ttxi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_xixixi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_etaetaxi_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphixi_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  rw [Metrics.deriv_derivFn_div_two_mul S.metricFn (xiCoord x) hf hf' hx.1]
  rw [Metrics.deriv_neg_derivFn_div_two_mul S.metricFn (xiCoord x) hf hf' hx.1]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf
  (simp (config := { failIfUnchanged := false }) only
    [tor_sinh_sq, tor_sinh_cu, tor_sinh_four];
    ring_nf)

/-- The angular component. Unlike the time and radial ones it carries no second derivative of the
profile. -/
lemma ricci_etaeta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 1) =
      (Real.cosh (xiCoord x) * conformal x * S.a ^ 2 * S.metricFn (xiCoord x) -
          Real.cosh (xiCoord x) * Real.cos (etaCoord x) * S.a ^ 2 *
            S.metricFn (xiCoord x) +
          conformal x ^ 3 * Real.cos (etaCoord x) -
          conformal x ^ 2 * Real.sin (etaCoord x) ^ 2 +
          conformal x * Real.sinh (xiCoord x) * S.a ^ 2 *
            deriv S.metricFn (xiCoord x) -
          2 * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 * S.metricFn (xiCoord x) +
          S.a ^ 2 * S.metricFn (xiCoord x)) /
        conformal x ^ 4 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_etaetaeta S x hx hcont hd]
    | rw [deriv_christoffel_xietaeta S x hx hcont hd hf]
    | rw [deriv_christoffel_phiphieta_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf
  (simp (config := { failIfUnchanged := false }) only
    [tor_sinh_sq, tor_sin_sq];
    ring_nf)

/-- The azimuthal component, in which the axial scale `a² sinh²ξ/D²` enters. -/
lemma ricci_phiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 2) =
      (Real.cosh (xiCoord x) ^ 2 * conformal x * Real.cos (etaCoord x) * S.a ^ 2 *
            S.metricFn (xiCoord x) +
          Real.cosh (xiCoord x) ^ 2 * Real.cos (etaCoord x) ^ 2 * S.a ^ 2 *
              S.metricFn (xiCoord x) +
          Real.cosh (xiCoord x) * conformal x * Real.cos (etaCoord x) *
              Real.sinh (xiCoord x) * S.a ^ 2 * deriv S.metricFn (xiCoord x) -
          Real.cosh (xiCoord x) * conformal x * S.a ^ 2 * S.metricFn (xiCoord x) -
          4 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
              Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 * S.metricFn (xiCoord x) -
          2 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) * S.a ^ 2 *
              S.metricFn (xiCoord x) +
          conformal x ^ 3 * Real.cos (etaCoord x) * Real.sinh (xiCoord x) ^ 2 -
          conformal x ^ 2 * Real.sin (etaCoord x) ^ 2 * Real.sinh (xiCoord x) ^ 2 +
          conformal x * Real.cos (etaCoord x) * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 *
              S.metricFn (xiCoord x) -
          conformal x * Real.sinh (xiCoord x) * S.a ^ 2 *
              deriv S.metricFn (xiCoord x) +
          4 * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 * S.metricFn (xiCoord x) +
          S.a ^ 2 * S.metricFn (xiCoord x)) /
        conformal x ^ 4 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_etaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_xiphiphi S x hx hcont hd hf]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf
  (simp (config := { failIfUnchanged := false }) only
    [tor_sinh_sq, tor_sin_sq];
    ring_nf)

/-!

## B. The off-diagonal components

-/

/-- The radial-angular component,
`Ric_{ξη} = sin η (1 - cosh ξ cos η)/(D² sinh ξ)`, the one off-diagonal component that does not
vanish. -/
lemma ricci_xieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 1) =
      Real.sin (etaCoord x) *
        (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (conformal x ^ 2 * Real.sinh (xiCoord x)) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_ttxi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_xixixi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_etaetaxi_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphixi_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  rw [Metrics.deriv_derivFn_div_two_mul S.metricFn (xiCoord x) hf hf' hx.1]
  rw [Metrics.deriv_neg_derivFn_div_two_mul S.metricFn (xiCoord x) hf hf' hx.1]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]
  rw [Real.sinh_sq]
  ring

/-- The angular-radial component, the mirror of `ricci_xieta`, with the same value. -/
lemma ricci_etaxi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 0) =
      Real.sin (etaCoord x) *
        (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (conformal x ^ 2 * Real.sinh (xiCoord x)) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [conformal, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_etaxieta S x hx hcont hd]
    | rw [deriv_christoffel_etaetaeta S x hx hcont hd]
    | rw [deriv_christoffel_phiphieta_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx]; ring_nf

/-- The `(t, x)` Ricci component vanishes. -/
private lemma ricci_tx_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_txit_symm S x hx hcont hd hf hf']
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(t, y)` Ricci component vanishes. -/
private lemma ricci_ty_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(t, z)` Ricci component vanishes. -/
private lemma ricci_tz_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(x, t)` Ricci component vanishes. -/
private lemma ricci_xt_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_ttxi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_xixixi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_etaetaxi_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphixi_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(x, z)` Ricci component vanishes. -/
private lemma ricci_xz_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_ttxi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_xixixi_any S x hx hcont hd hf hf']
    | rw [deriv_christoffel_etaetaxi_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphixi_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(y, t)` Ricci component vanishes. -/
private lemma ricci_yt_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_etaetaeta S x hx hcont hd]
    | rw [deriv_christoffel_phiphieta_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(y, z)` Ricci component vanishes. -/
private lemma ricci_yz_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_etaetaeta S x hx hcont hd]
    | rw [deriv_christoffel_phiphieta_symm S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(z, t)` Ricci component vanishes. -/
private lemma ricci_zt_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(z, x)` Ricci component vanishes. -/
private lemma ricci_zx_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_phixiphi S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The `(z, y)` Ricci component vanishes. -/
private lemma ricci_zy_eq_zero (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_phietaphi S x hx hcont hd]
    | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
        (by intro y; simp [christoffel])]
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- Every Ricci component vanishes outside the diagonal and outside the `(ξ, η)` pair. -/
lemma ricciComp_eq_zero_of_ne (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hξη : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hηξ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.ricciComp x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν
  · exact absurd rfl hσν
  · exact ricci_tx_eq_zero S x hx hcont hd hf hf'
  · exact ricci_ty_eq_zero S x hx hcont hd hf
  · exact ricci_tz_eq_zero S x hx hcont hd hf
  · exact ricci_xt_eq_zero S x hx hcont hd hf hf'
  · exact absurd rfl hσν
  · exact absurd ⟨rfl, rfl⟩ hξη
  · exact ricci_xz_eq_zero S x hx hcont hd hf hf'
  · exact ricci_yt_eq_zero S x hx hcont hd hf
  · exact absurd ⟨rfl, rfl⟩ hηξ
  · exact absurd rfl hσν
  · exact ricci_yz_eq_zero S x hx hcont hd hf
  · exact ricci_zt_eq_zero S x hx hcont hd hf
  · exact ricci_zx_eq_zero S x hx hcont hd hf
  · exact ricci_zy_eq_zero S x hx hcont hd hf
  · exact absurd rfl hσν

/-!

## C. The Ricci scalar

The metric is diagonal, so the trace against the inverse metric keeps only the four diagonal
components, weighted by `-f⁻¹`, `f`, `D²/a²` and `D²/(a² sinh²ξ)`. Clearing the denominators and
reducing `sinh²ξ` and `sin²η` leaves one polynomial over `D² sinh ξ a²`.

-/

/-- The Ricci scalar
`R = (2 D (cosh ξ cos η a² f' + sinh ξ a² f + 3 sinh ξ f) - 2 D² sinh ξ (sin²η - a² f'') -
4 sinh³ξ a² f - 6 cosh ξ cos η sinh ξ a² f)/(D² sinh ξ a²)`, in the combination of profile and
chart coordinates that the trace produces. -/
lemma ricciScalar_eq (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.ricciScalar x =
      (2 * Real.cosh (xiCoord x) * conformal x * Real.cos (etaCoord x) * S.a ^ 2 *
            deriv S.metricFn (xiCoord x) +
          2 * Real.cosh (xiCoord x) * conformal x * Real.sinh (xiCoord x) * S.a ^ 2 *
              S.metricFn (xiCoord x) -
          6 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) * Real.sinh (xiCoord x) *
              S.a ^ 2 * S.metricFn (xiCoord x) +
          2 * conformal x ^ 3 * Real.cos (etaCoord x) * Real.sinh (xiCoord x) -
          2 * conformal x ^ 2 * Real.sin (etaCoord x) ^ 2 * Real.sinh (xiCoord x) -
          conformal x ^ 2 * Real.sinh (xiCoord x) * S.a ^ 2 *
              deriv (deriv S.metricFn) (xiCoord x) +
          2 * conformal x * Real.cos (etaCoord x) * Real.sinh (xiCoord x) * S.a ^ 2 *
              S.metricFn (xiCoord x) +
          2 * conformal x * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 *
              deriv S.metricFn (xiCoord x) -
          2 * conformal x * S.a ^ 2 * deriv S.metricFn (xiCoord x) -
          4 * Real.sinh (xiCoord x) ^ 3 * S.a ^ 2 * S.metricFn (xiCoord x) +
          6 * Real.sinh (xiCoord x) * S.a ^ 2 * S.metricFn (xiCoord x)) /
        (conformal x ^ 2 * Real.sinh (xiCoord x) * S.a ^ 2) := by
  have hdiag : ∀ k l : Fin 1 ⊕ Fin 3, k ≠ l → S.toCoordinateMetric.ginvComp x k l = 0 := by
    intro k l hkl
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x hkl
  rw [CoordinateMetric.ricciScalar_eq_diag _ _ hdiag]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    toCoordinateMetric_ginvComp, ginvComp_tt, ginvComp_xixi, ginvComp_etaeta,
    ginvComp_phiphi, scale, axialScale]
  rw [ricci_tt S x hx hcont hd hf hf', ricci_xixi S x hx hcont hd hf hf',
    ricci_etaeta S x hx hcont hd hf, ricci_phiphi S x hx hcont hd hf]
  simp only [conformal]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx, a_ne_zero S hx]
  ring_nf

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
