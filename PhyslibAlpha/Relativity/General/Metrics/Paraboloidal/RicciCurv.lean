/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.RiemannCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Ricci curvature of the static paraboloidal metric

The Ricci tensor of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`, and its Ricci
scalar.

## i. Overview

The Ricci tensor is the trace `Ric_{σν} = ∑ ρ, R^ρ_{σρν}` of the coordinate Riemann tensor, so a
component combines two derivatives of the connection with a contraction of connection products. The
derivatives are those of `Paraboloidal/ChristoffelDeriv.lean`, stated for an arbitrary direction,
and the products are read off the table `christoffel`; a component is therefore evaluated by
rewriting
every derivative in the trace and expanding the symbols, then normalizing the resulting expression
in the profile, its derivatives, the radial coordinate `σ`, the angle `τ` and the scale
`A² = σ² + τ²`. The normal form is the value stated below.

The paraboloidal chart is not diagonal in its Ricci tensor. The scale `A² = σ² + τ²` couples the two
paraboloidal coordinates, so `Ric_{στ}` does not vanish; the time-space pairs `(t, σ)`, `(t, τ)` and
`(t, φ)` vanish, as they must in a static chart, and so do `(σ, φ)` and `(τ, φ)`. The four diagonal
components are the sums of the principal Riemann components that the trace over `ρ` selects, and
the Ricci scalar is their contraction against the diagonal inverse metric.

The chart has no length parameter, and its axial scale `σ²τ²` factorizes, so every value below is a
sum of terms in `f`, `f'`, `f''`, `σ`, `τ` and `A²` alone; no trigonometric or hyperbolic factor
survives, unlike in the spheroidal and hyperboloidal charts.

## ii. Key results

- `ParaboloidalMetric.ricci_tt`, `ricci_sigmasigma`, `ricci_tautau`, `ricci_phiphi` : the four
  diagonal components.
- `ParaboloidalMetric.ricci_sigmatau`, `ricci_tausigma` : the two nonvanishing off-diagonal
  components.
- `ParaboloidalMetric.ricciComp_eq_zero_of_ne` : every other off-diagonal component vanishes.
- `ParaboloidalMetric.ricciScalar_eq` : the Ricci scalar, the trace against the inverse metric.

## iii. Table of contents

- A. The diagonal components
- B. The off-diagonal components
- C. The Ricci scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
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

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## A. The diagonal components

-/

/-- The time-time component, the sum of the principal components `R^σ_{tσt}` and `R^φ_{tφt}`
that the trace over `ρ` leaves. -/
lemma ricci_tt    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inl 0) =
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * radialCoord x *
        (S.scale x)⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) *
        (radialCoord x)⁻¹ * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
        (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) +
      S.metricFn (radialCoord x) * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) *
        (1 / 2) := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_sigmasigmasigma_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The radial component at `σ`, the sum of the principal components `R^t_{σtσ}` and
`R^φ_{σφσ}`. -/
lemma ricci_sigmasigma    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 0) =
      _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) *
        (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
        radialCoord x * (S.scale x)⁻¹ * (-1 / 2) +
      _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
        (radialCoord x)⁻¹ * (-1 / 2) -
      polarAngle x ^ 2 * (S.scale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_sigmasigmasigma_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The angular component at `τ`, the sum of the principal components `R^t_{τtτ}`,
`R^σ_{τστ}` and `R^φ_{τφτ}`. -/
lemma ricci_tautau    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 1) =
      -(_root_.deriv S.metricFn (radialCoord x) * radialCoord x) - S.metricFn (radialCoord x) -
      S.metricFn (radialCoord x) * radialCoord x * (radialCoord x)⁻¹ +
      S.metricFn (radialCoord x) * radialCoord x ^ 2 * (S.scale x)⁻¹ +
      (S.scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹ := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The angular component at `φ`, the sum of the principal components `R^t_{φtφ}`,
`R^σ_{φσφ}` and `R^τ_{φτφ}`. -/
lemma ricci_phiphi    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 2) =
      -(_root_.deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2) +
      S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 * (radialCoord x)⁻¹ -
      S.metricFn (radialCoord x) * radialCoord x ^ 2 * polarAngle x ^ 2 * (S.scale x)⁻¹ -
      S.metricFn (radialCoord x) * polarAngle x ^ 2 +
      radialCoord x ^ 2 * polarAngle x * (S.scale x)⁻¹ * (polarAngle x)⁻¹ -
      radialCoord x ^ 4 * (S.scale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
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

/-- The component `Ric_{στ}`. It does not vanish: the scale `A² = σ² + τ²` couples the two
paraboloidal coordinates, so the paraboloidal Ricci tensor is not diagonal. -/
lemma ricci_sigmatau    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 1) =
      (polarAngle x)⁻¹ * radialCoord x * (S.scale x)⁻¹ -
        (polarAngle x)⁻¹ * (radialCoord x)⁻¹ := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_sigmasigmasigma_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The component `Ric_{τσ}`, the mirror of `ricci_sigmatau` in the index order of the trace. -/
lemma ricci_tausigma    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 0) =
      (S.scale x)⁻¹ * radialCoord x * (polarAngle x)⁻¹ -
        (polarAngle x)⁻¹ * (radialCoord x)⁻¹ := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- The component `Ric_{tσ}` vanishes. -/
lemma ricci_tsigma_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_sigmasigmasigma_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{tτ}` vanishes. -/
lemma ricci_ttau_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{tφ}` vanishes. -/
lemma ricci_tphi_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{σt}` vanishes. -/
lemma ricci_sigmat_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_sigmasigmasigma_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{τt}` vanishes. -/
lemma ricci_taut_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{φt}` vanishes. -/
lemma ricci_phit_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inl 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{σφ}` vanishes. -/
lemma ricci_sigmaphi_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
    | rw [deriv_christoffel_sigmasigmasigma_any S x hf hx.1 hf' (eventual_metricFn_diff S hd)
        (eventually_metricFn_ne S hx hcont)]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{φσ}` vanishes. -/
lemma ricci_phisigma_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 0) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{τφ}` vanishes. -/
lemma ricci_tauphi_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- The component `Ric_{φτ}` vanishes. -/
lemma ricci_phitau_eq_zero    (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.ricciComp x (Sum.inr 2) (Sum.inr 1) = 0 := by
  rw [CoordinateMetric.ricciComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]

/-- Every off-diagonal Ricci component vanishes, except for the pair `(σ, τ)` and its mirror. -/
lemma ricciComp_eq_zero_of_ne (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hστ : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hτσ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.ricciComp x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν
  · exact absurd rfl hσν
  · exact ricci_tsigma_eq_zero S x hx hcont hd hf hf'
  · exact ricci_ttau_eq_zero S x hx hcont hd hf
  · exact ricci_tphi_eq_zero S x hx hcont hd hf
  · exact ricci_sigmat_eq_zero S x hx hcont hd hf hf'
  · exact absurd rfl hσν
  · exact absurd ⟨rfl, rfl⟩ hστ
  · exact ricci_sigmaphi_eq_zero S x hx hcont hd hf hf'
  · exact ricci_taut_eq_zero S x hx hcont hd hf
  · exact absurd ⟨rfl, rfl⟩ hτσ
  · exact absurd rfl hσν
  · exact ricci_tauphi_eq_zero S x hx hcont hd hf
  · exact ricci_phit_eq_zero S x hx hcont hd hf
  · exact ricci_phisigma_eq_zero S x hx hcont hd hf
  · exact ricci_phitau_eq_zero S x hx hcont hd hf
  · exact absurd rfl hσν

/-!

## C. The Ricci scalar

-/

/-- The Ricci scalar, the trace of the Ricci tensor against the inverse metric. Only the four
diagonal components contribute, as the inverse metric is diagonal. -/
lemma ricciScalar_eq (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.ricciScalar x =
      -(S.metricFn (radialCoord x))⁻¹ *
        (_root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) * radialCoord x *
            (S.scale x)⁻¹ * (1 / 2) +
          _root_.deriv S.metricFn (radialCoord x) * S.metricFn (radialCoord x) *
            (radialCoord x)⁻¹ * (1 / 2) +
          _root_.deriv S.metricFn (radialCoord x) ^ 2 * (1 / 2) +
          _root_.deriv S.metricFn (radialCoord x) ^ 2 * S.metricFn (radialCoord x) *
            (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) +
          S.metricFn (radialCoord x) * _root_.deriv (_root_.deriv S.metricFn) (radialCoord x) *
            (1 / 2)) +
      S.metricFn (radialCoord x) *
        (_root_.deriv (_root_.deriv S.metricFn) (radialCoord x) * S.metricFn (radialCoord x) *
            (S.metricFn (radialCoord x))⁻¹ ^ 2 * (-1 / 2) +
          _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
            radialCoord x * (S.scale x)⁻¹ * (-1 / 2) +
          _root_.deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
            (radialCoord x)⁻¹ * (-1 / 2) -
          polarAngle x ^ 2 * (S.scale x)⁻¹ ^ 2) +
      (S.scale x)⁻¹ *
        (-(_root_.deriv S.metricFn (radialCoord x) * radialCoord x) - S.metricFn (radialCoord x) -
          S.metricFn (radialCoord x) * radialCoord x * (radialCoord x)⁻¹ +
          S.metricFn (radialCoord x) * radialCoord x ^ 2 * (S.scale x)⁻¹ +
          (S.scale x)⁻¹ * polarAngle x * (polarAngle x)⁻¹) +
      (S.axialScale x)⁻¹ *
        (-(_root_.deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2) +
          S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 * (radialCoord x)⁻¹ -
          S.metricFn (radialCoord x) * radialCoord x ^ 2 * polarAngle x ^ 2 * (S.scale x)⁻¹ -
          S.metricFn (radialCoord x) * polarAngle x ^ 2 +
          radialCoord x ^ 2 * polarAngle x * (S.scale x)⁻¹ * (polarAngle x)⁻¹ -
          radialCoord x ^ 4 * (S.scale x)⁻¹ ^ 2) := by
  have hdiag : ∀ k l : Fin 1 ⊕ Fin 3, k ≠ l → S.toCoordinateMetric.ginvComp x k l = 0 := by
    intro k l hkl
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x hkl
  rw [CoordinateMetric.ricciScalar_eq_diag _ _ hdiag]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    toCoordinateMetric_ginvComp, ginvComp_tt, ginvComp_sigmasigma, ginvComp_tautau, ginvComp_phiphi]
  rw [ricci_tt S x hx hcont hd hf hf', ricci_sigmasigma S x hx hcont hd hf hf',
    ricci_tautau S x hx hcont hd hf, ricci_phiphi S x hx hcont hd hf]
  ring

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
