/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.RicciCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Einstein tensor of the static toroidal metric

The trace reversal `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of the Ricci tensor of
`g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²D⁻² dη² + a² sinh²ξ D⁻² dφ²`, with `D = cosh ξ - cos η`.

## i. Overview

The metric is diagonal, so the trace reversal changes only the four diagonal components: the
correction `-(1/2) R g_{σν}` vanishes wherever `g_{σν}` does. In particular the off-diagonal part of
the Einstein tensor is exactly that of the Ricci tensor, and the chart keeps the single
nonvanishing pair `G_{ξη} = Ric_{ξη} = sin η (1 - cosh ξ cos η)/(D² sinh ξ)`.

Each diagonal component is the difference of the corresponding Ricci component and half the scalar
curvature weighted by the metric component, so the values below follow from the Ricci components,
from `ricciScalar_eq` and from the component values of the metric by clearing denominators.

## ii. Key results

- `ToroidalMetric.einstein_tt`, `einstein_xixi`, `einstein_etaeta`, `einstein_phiphi` : the four
  diagonal components.
- `ToroidalMetric.einstein_xieta` : the one nonvanishing off-diagonal component.
- `ToroidalMetric.einsteinComp_eq_zero_of_ne` : every other off-diagonal component
  vanishes.

## iii. Table of contents

- A. The diagonal components
- B. The off-diagonal component

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 (Sec. 8.4).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The diagonal components

-/

/-- The time-time component of the Einstein tensor. -/
lemma einstein_tt (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inl 0) (Sum.inl 0) =
      S.metricFn (xiCoord x) *
        (Real.cosh (xiCoord x) * conformal x * Real.cos (etaCoord x) * S.a ^ 2 *
              deriv S.metricFn (xiCoord x) +
            2 * Real.cosh (xiCoord x) * conformal x * Real.sinh (xiCoord x) *
                S.a ^ 2 * S.metricFn (xiCoord x) -
            6 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
                Real.sinh (xiCoord x) * S.a ^ 2 * S.metricFn (xiCoord x) +
            2 * conformal x ^ 3 * Real.cos (etaCoord x) * Real.sinh (xiCoord x) -
            2 * conformal x ^ 2 * Real.sin (etaCoord x) ^ 2 * Real.sinh (xiCoord x) +
            2 * conformal x * Real.cos (etaCoord x) * Real.sinh (xiCoord x) * S.a ^ 2 *
                S.metricFn (xiCoord x) +
            conformal x * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 *
                deriv S.metricFn (xiCoord x) -
            conformal x * S.a ^ 2 * deriv S.metricFn (xiCoord x) -
            4 * Real.sinh (xiCoord x) ^ 3 * S.a ^ 2 * S.metricFn (xiCoord x) +
            6 * Real.sinh (xiCoord x) * S.a ^ 2 * S.metricFn (xiCoord x)) /
        (2 * conformal x ^ 2 * Real.sinh (xiCoord x) * S.a ^ 2) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_tt S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_tt]
  simp only [conformal]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx, a_ne_zero S hx]
  ring_nf

/-- The radial component of the Einstein tensor. -/
lemma einstein_xixi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 0) =
      -(2 * Real.cosh (xiCoord x) ^ 2 * conformal x * Real.cos (etaCoord x) *
              S.a ^ 2 * S.metricFn (xiCoord x) +
            2 * Real.cosh (xiCoord x) ^ 2 * Real.cos (etaCoord x) ^ 2 * S.a ^ 2 *
                S.metricFn (xiCoord x) +
            Real.cosh (xiCoord x) * conformal x * Real.cos (etaCoord x) *
                Real.sinh (xiCoord x) * S.a ^ 2 * deriv S.metricFn (xiCoord x) -
            2 * Real.cosh (xiCoord x) * conformal x * S.a ^ 2 *
                S.metricFn (xiCoord x) -
            4 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
                Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 * S.metricFn (xiCoord x) -
            4 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) * S.a ^ 2 *
                S.metricFn (xiCoord x) +
            2 * conformal x ^ 3 * Real.cos (etaCoord x) * Real.sinh (xiCoord x) ^ 2 -
            2 * conformal x ^ 2 * Real.sin (etaCoord x) ^ 2 *
                Real.sinh (xiCoord x) ^ 2 +
            conformal x * Real.sinh (xiCoord x) ^ 3 * S.a ^ 2 *
                deriv S.metricFn (xiCoord x) -
            conformal x * Real.sinh (xiCoord x) * S.a ^ 2 *
                deriv S.metricFn (xiCoord x) +
            4 * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 * S.metricFn (xiCoord x) +
            2 * S.a ^ 2 * S.metricFn (xiCoord x)) /
        (2 * conformal x ^ 2 * Real.sinh (xiCoord x) ^ 2 * S.a ^ 2 *
          S.metricFn (xiCoord x)) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_xixi S x hx hcont hd hf hf',
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_xixi]
  simp only [conformal]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx, a_ne_zero S hx]
  ring_nf

/-- The angular component of the Einstein tensor. -/
lemma einstein_etaeta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 1) (Sum.inr 1) =
      S.a ^ 2 *
        (-2 * Real.cosh (xiCoord x) * conformal x * Real.cos (etaCoord x) *
              deriv S.metricFn (xiCoord x) +
            4 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
                Real.sinh (xiCoord x) * S.metricFn (xiCoord x) +
            conformal x ^ 2 * Real.sinh (xiCoord x) *
                deriv (deriv S.metricFn) (xiCoord x) -
            2 * conformal x * Real.cos (etaCoord x) * Real.sinh (xiCoord x) *
                S.metricFn (xiCoord x) +
            2 * conformal x * deriv S.metricFn (xiCoord x) -
            4 * Real.sinh (xiCoord x) * S.metricFn (xiCoord x)) /
        (2 * conformal x ^ 4 * Real.sinh (xiCoord x)) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_etaeta S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_etaeta]
  simp only [conformal, scale]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx, a_ne_zero S hx]
  ring_nf

/-- The azimuthal component of the Einstein tensor. -/
lemma einstein_phiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 2) (Sum.inr 2) =
      S.a ^ 2 *
        (2 * Real.cosh (xiCoord x) ^ 2 * conformal x * Real.cos (etaCoord x) *
              S.metricFn (xiCoord x) +
            2 * Real.cosh (xiCoord x) ^ 2 * Real.cos (etaCoord x) ^ 2 *
                S.metricFn (xiCoord x) -
            2 * Real.cosh (xiCoord x) * conformal x * Real.sinh (xiCoord x) ^ 2 *
                S.metricFn (xiCoord x) -
            2 * Real.cosh (xiCoord x) * conformal x * S.metricFn (xiCoord x) -
            2 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
                Real.sinh (xiCoord x) ^ 2 * S.metricFn (xiCoord x) -
            4 * Real.cosh (xiCoord x) * Real.cos (etaCoord x) *
                S.metricFn (xiCoord x) +
            conformal x ^ 2 * Real.sinh (xiCoord x) ^ 2 *
                deriv (deriv S.metricFn) (xiCoord x) -
            2 * conformal x * Real.sinh (xiCoord x) ^ 3 *
                deriv S.metricFn (xiCoord x) +
            4 * Real.sinh (xiCoord x) ^ 4 * S.metricFn (xiCoord x) +
            2 * Real.sinh (xiCoord x) ^ 2 * S.metricFn (xiCoord x) +
            2 * S.metricFn (xiCoord x)) /
        (2 * conformal x ^ 4) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_phiphi S x hx hcont hd hf,
    ricciScalar_eq S x hx hcont hd hf hf', toCoordinateMetric_gComp, gComp_phiphi]
  simp only [conformal, axialScale]
  field_simp [hx.1, conformal_ne_zero S hx, sinh_ne_zero S hx, a_ne_zero S hx]
  ring_nf

/-!

## B. The off-diagonal component

-/

/-- The radial-angular component of the Einstein tensor, which is the Ricci component itself because
`g_{ξη}` vanishes. -/
lemma einstein_xieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.einsteinComp x (Sum.inr 0) (Sum.inr 1) =
      Real.sin (etaCoord x) *
        (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (conformal x ^ 2 * Real.sinh (xiCoord x)) := by
  rw [CoordinateMetric.einsteinComp_def, ricci_xieta S x hx hcont hd hf hf',
    toCoordinateMetric_gComp, gComp_off S x (α := Sum.inr 0) (β := Sum.inr 1) (by simp)]
  ring


/-- Every off-diagonal Einstein component vanishes, except for the pair `(ξ, η)` and its mirror.
The Ricci component vanishes off that pair by `ricciComp_eq_zero_of_ne` and the metric component by
the diagonal shape of the chart. -/
lemma einsteinComp_eq_zero_of_ne (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x))
    {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν)
    (hξη : ¬(σ = Sum.inr 0 ∧ ν = Sum.inr 1)) (hηξ : ¬(σ = Sum.inr 1 ∧ ν = Sum.inr 0)) :
    S.toCoordinateMetric.einsteinComp x σ ν = 0 := by
  rw [CoordinateMetric.einsteinComp_def,
    ricciComp_eq_zero_of_ne S x hx hcont hd hf hf' hσν hξη hηξ,
    toCoordinateMetric_gComp, gComp_off S x hσν]
  ring

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
