/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.RiemannCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Ricci curvature of the static spheroidal metric

The Ricci tensor of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² +
a² sinh²ξ sin²η dφ²`, and its Ricci scalar.

## i. Overview

The Ricci tensor is the trace `Ric_{σν} = ∑ ρ, R^ρ_{σρν}` of the coordinate Riemann tensor, so a
component combines two derivatives of the connection with a contraction of connection products. The
derivatives are those of `Spheroidal/ChristoffelDeriv.lean`, stated for an arbitrary direction, and
the products are read off the table `christoffel`; a component is therefore evaluated by rewriting
every derivative in the trace and expanding the symbols, then normalizing the resulting
expression in the profile, its derivatives, the two scales and `sinh ξ`, `cosh ξ`,
`sin η`, `cos η`; that normal form is the value stated below.

The spheroidal chart is not diagonal in its Ricci tensor. The scale `A² = a²(sinh²ξ + sin²η)`
couples the two coordinates, so `Ric_{ξη}` does not vanish; the time-space pairs `(t, ξ)`, `(t, η)`
and `(t, φ)` vanish, as they must in a static chart, and so do `(ξ, φ)` and `(η, φ)`. The four
diagonal components are the sums of the three principal Riemann components that the trace over `ρ`
selects, and the Ricci scalar is their contraction against the diagonal inverse metric.

## ii. Key results

- `SpheroidalMetric.ricci_tt`, `ricci_xixi`, `ricci_etaeta`, `ricci_phiphi` : the four diagonal
  components.
- `SpheroidalMetric.ricci_xieta`, `ricci_etaxi` : the two nonvanishing off-diagonal components.
- `SpheroidalMetric.ricciComp_eq_zero_of_ne` : every other off-diagonal component vanishes.
- `SpheroidalMetric.ricciScalar_eq` : the Ricci scalar, the trace against the inverse metric.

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

-- The branches of `repeat first` below are tried on every goal of the trace, so the linters
-- report the ones that do not apply to a particular component.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-!

## A. The diagonal components

-/

/-- The time-time component, the sum of the three principal components `R^ξ_{tξt}`,
`R^η_{tηt}` and `R^φ_{tφt}` that the trace over `ρ` leaves. -/
lemma ricci_tt (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inl 0) =
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (S.scale x)⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ * (1 / 2) + _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 2) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The radial-radial component, carrying the three spatial components at `σ = ξ`. -/
lemma ricci_xixi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 0) =
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * (S.scale x)⁻¹ * (-1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
      Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ * (-1 / 2) - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 - S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 - S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 + S.a ^ 4 *
      Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The angular component in the `η` direction, carrying the three spatial components
at `σ = η`. -/
lemma ricci_etaeta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 1) =
      -(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x)) - S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) ^ 2 - S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 + S.metricFn (radialCoord x) * S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ -
      S.metricFn (radialCoord x) * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ -
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 *
      S.axialScale x * (S.axialScale x)⁻¹ ^ 2 + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * Real.cos (polarAngle x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ + S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The angular component in the `φ` direction, carrying the three spatial components
at `σ = φ`. -/
lemma ricci_phiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 2) =
      -(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2) -
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.sin (polarAngle x) ^ 2 - S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 -
      S.metricFn (radialCoord x) * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ +
      S.metricFn (radialCoord x) * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
      Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ +
      S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.scale x *
      (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
      Real.cos (polarAngle x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 + S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
      Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 + S.a ^ 4 *
      Real.sinh (radialCoord x) ^ 4 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
      Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹ := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-!

## B. The off-diagonal components

-/

/-- The component `Ric_{ξη}`. It does not vanish: the scale `A² = a²(sinh²ξ + sin²η)`
couples the two coordinates, so the spheroidal Ricci tensor is not diagonal. -/
lemma ricci_xieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 1) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
      Real.sin (polarAngle x) * Real.cos (polarAngle x) * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * 2) + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
      (S.axialScale x)⁻¹ * (S.scale x)⁻¹ + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) *
      (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The component `Ric_{ηξ}`, the mirror of `ricci_xieta` in the index order of the trace. -/
lemma ricci_etaxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 0) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
      Real.sin (polarAngle x) * Real.cos (polarAngle x) * S.axialScale x *
      (S.axialScale x)⁻¹ ^ 2 * 2) + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) * Real.cos (polarAngle x) *
      (S.scale x)⁻¹ * (S.axialScale x)⁻¹ + S.a ^ 4 * Real.sinh (radialCoord x) ^ 3 *
      Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) *
      (S.axialScale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The component `Ric_{tξ}` vanishes. -/
lemma ricci_txi_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{ξt}` vanishes. -/
lemma ricci_xit_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{tη}` vanishes. -/
lemma ricci_teta_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{ηt}` vanishes. -/
lemma ricci_etat_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{tφ}` vanishes. -/
lemma ricci_tphi_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{φt}` vanishes. -/
lemma ricci_phit_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{ξφ}` vanishes. -/
lemma ricci_xiphi_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
    | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttr_symm S x 0]
    | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_rrr_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{φξ}` vanishes. -/
lemma ricci_phixi_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{ηφ}` vanishes. -/
lemma ricci_etaphi_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{φη}` vanishes. -/
lemma ricci_phieta_eq_zero (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_thetather S x hx hcont hd]
    | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
    | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
    | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphir S x hx hcont hd]
    | rw [deriv_christoffel_rphiphi S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
    | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
    | rw [deriv_christoffel_phiphitheta_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- Every off-diagonal Ricci component vanishes, except for the pair `(ξ, η)` and its mirror. -/
lemma ricciComp_eq_zero_of_ne (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hξη : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hηξ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.ricciComp x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν
  · exact absurd rfl hσν
  · exact ricci_txi_eq_zero S x hx hcont hd hf hf'
  · exact ricci_teta_eq_zero S x hx hcont hd hf
  · exact ricci_tphi_eq_zero S x hx hcont hd hf
  · exact ricci_xit_eq_zero S x hx hcont hd hf hf'
  · exact absurd rfl hσν
  · exact absurd ⟨rfl, rfl⟩ hξη
  · exact ricci_xiphi_eq_zero S x hx hcont hd hf hf'
  · exact ricci_etat_eq_zero S x hx hcont hd hf
  · exact absurd ⟨rfl, rfl⟩ hηξ
  · exact absurd rfl hσν
  · exact ricci_etaphi_eq_zero S x hx hcont hd hf
  · exact ricci_phit_eq_zero S x hx hcont hd hf
  · exact ricci_phixi_eq_zero S x hx hcont hd hf
  · exact ricci_phieta_eq_zero S x hx hcont hd hf
  · exact absurd rfl hσν

/-!

## C. The Ricci scalar

-/

/-- The Ricci scalar, the trace of the Ricci tensor against the inverse metric. Only the four
diagonal components contribute, as the inverse metric is diagonal. -/
lemma ricciScalar_eq (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciScalar x =
      -(S.metricFn (radialCoord x))⁻¹ * (_root_.deriv S.metricFn (radialCoord x) *
      S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) *
      Real.cosh (radialCoord x) * (S.scale x)⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * S.a ^ 2 *
      Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 *
      (S.axialScale x)⁻¹ * (1 / 2) + _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
      (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) + S.metricFn (radialCoord x) *
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * (1 / 2))
      + S.metricFn (radialCoord x) *
        (_root_.deriv (_root_.deriv S.metricFn) (radialCoord x) *
        S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 2) +
        _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
        Real.cosh (radialCoord x) * Real.sinh (radialCoord x) * (S.scale x)⁻¹ * (-1 / 2) +
        _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
        Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ * (-1 / 2) - S.a ^ 2 *
        Real.cosh (radialCoord x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 - S.a ^ 2 *
        Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.axialScale x *
        (S.axialScale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * S.scale x *
        (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 *
        Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ ^ 2 +
        S.a ^ 4 * Real.cosh (radialCoord x) ^ 2 * Real.sinh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ ^ 2)
      + (S.scale x)⁻¹ * (-(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
        Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) -
        S.metricFn (radialCoord x) * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 -
        S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 +
        S.metricFn (radialCoord x) * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 *
        Real.cosh (radialCoord x) ^ 2 * (S.scale x)⁻¹ - S.metricFn (radialCoord x) *
        S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ - S.a ^ 2 *
        Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 * S.axialScale x *
        (S.axialScale x)⁻¹ ^ 2 + S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * S.axialScale x * (S.axialScale x)⁻¹ ^ 2 + S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * (S.scale x)⁻¹ * Real.cos (polarAngle x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ + S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ ^ 2)
      + (S.axialScale x)⁻¹ * (-(_root_.deriv S.metricFn (radialCoord x) * S.a ^ 2 *
        Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) - S.metricFn (radialCoord x) * S.a ^ 2 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 -
        S.metricFn (radialCoord x) * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 - S.metricFn (radialCoord x) * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ + S.metricFn (radialCoord x) * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 *
        Real.sin (polarAngle x) ^ 4 * (S.axialScale x)⁻¹ + S.a ^ 2 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * S.scale x *
        (S.scale x)⁻¹ ^ 2 - S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 *
        Real.cos (polarAngle x) ^ 2 * S.scale x * (S.scale x)⁻¹ ^ 2 + S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
        Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 + S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 4 * Real.sin (polarAngle x) ^ 2 * (S.axialScale x)⁻¹ *
        Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹) := by
  have hdiag : ∀ k l : Fin 1 ⊕ Fin 3, k ≠ l → S.toCoordinateMetric.ginvComp x k l = 0 := by
    intro k l hkl
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x hkl
  rw [CoordinateMetric.ricciScalar_eq_diag _ _ hdiag]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    toCoordinateMetric_ginvComp, ginvComp_tt, ginvComp_rr, ginvComp_thetatheta,
    ginvComp_phiphi]
  rw [ricci_tt S x hx hcont hd hf hf', ricci_xixi S x hx hcont hd hf hf',
    ricci_etaeta S x hx hcont hd hf, ricci_phiphi S x hx hcont hd hf]
  ring

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
