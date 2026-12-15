/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Kretschmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The covariant Riemann components of the static paraboloidal chart

The six independent nonvanishing covariant components of the chart whose two index pairs agree, the
two components that mix the axial indices, and the fourteen patterns of vanishing components.

## i. Overview

A covariant component `R_{ρσμν}` of the static paraboloidal chart pairs the index set `{ρ, σ}`
with the index set `{μ, ν}`. Because the metric is diagonal, the covariant component is the mixed
component multiplied by the single diagonal entry `g_{ρρ}`, as recorded in
`Paraboloidal/Kretschmann.lean`.

The mixed components of `Paraboloidal/RiemannCurv.lean` are listed with the upper index first.
The six components whose two pairs agree, `R_{tσtσ}`, `R_{tτtτ}`, `R_{tφtφ}`, `R_{στστ}`,
`R_{σφσφ}` and `R_{τφτφ}`, are the lowering `g_{ρρ} R^ρ_{σμν}` of the mixed components, and
section A evaluates them. The axial scale `A² = σ² + τ²` couples `σ` and `τ`, so two components
whose pairs differ,
`R_{σφτφ}` and `R_{τφσφ}`, do not vanish either; section B evaluates them. Every other component
vanishes: section C records one representative for each of the fourteen pairs of distinct index
pairs, in the orientation with the pairs increasing.

## ii. Key results

- `ParaboloidalMetric.covariantRiemann_tsigmatsigma`, `covariantRiemann_ttauttau`,
  `covariantRiemann_tphitphi`, `covariantRiemann_sigmatausigmatau`,
  `covariantRiemann_sigmaphisigmaphi`,
  `covariantRiemann_tauphitauphi` : the six components whose two index pairs agree.
- `ParaboloidalMetric.covariantRiemann_sigmaphitauphi` and
  `covariantRiemann_tauphisigmaphi` : the two components whose pairs differ but which the
  paraboloidal scale keeps from vanishing.
- `ParaboloidalMetric.covariantRiemann_zero_tsigmattau` and its thirteen companions : the
  vanishing of one representative per pair of distinct index pairs.

## iii. Table of contents

- A. The six components whose index pairs agree
- B. The components that mix the axial indices
- C. The fourteen patterns of vanishing components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

-- The branches of `repeat first` below are tried on every goal of a component, so the linters
-- report the ones that do not apply to that particular component.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## A. The six components whose index pairs agree

Each is the lowering of a mixed component with the diagonal metric:
`R_{ρσρσ} = g_{ρρ} R^ρ_{σρσ}`, so the value is the mixed one multiplied by a single diagonal entry.

-/

/-- `R_{tσtσ} = f''/2` for the static paraboloidal metric. -/
lemma covariantRiemann_tsigmatsigma (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      deriv (deriv S.metricFn) (radialCoord x) / 2 := by
  rw [covariantRiemann_apply, riemann_tsigmatsigma S x hx hcont hd hf hf', gComp_tt]
  field_simp [hx.1]

/-- `R_{tτtτ} = f f' σ/2` for the static paraboloidal metric. -/
lemma covariantRiemann_ttauttau (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) * radialCoord x / 2 := by
  rw [covariantRiemann_apply, riemann_ttauttau S x hx hcont hd hf, gComp_tt]
  ring

/-- `R_{tφtφ} = f f' στ²/2` for the static paraboloidal metric. -/
lemma covariantRiemann_tphitphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
        radialCoord x * polarAngle x ^ 2 / 2 := by
  rw [covariantRiemann_apply, riemann_tphitphi S x hx hcont hd hf, gComp_tt]
  ring

/-- `R_{στστ}` equals `-1 + σ²/A² - f' σ/(2f)` for the static paraboloidal metric. -/
lemma covariantRiemann_sigmatausigmatau (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      -1 + radialCoord x ^ 2 * (S.scale x)⁻¹ -
        deriv S.metricFn (radialCoord x) * radialCoord x * (S.metricFn (radialCoord x))⁻¹ *
          (1 / 2) := by
  rw [covariantRiemann_apply, riemann_sigmatausigmatau S x hx hcont hd hf, gComp_sigmasigma]
  field_simp [hx.1]
  ring

/-- `R_{σφσφ} = -f' στ²/(2f)` for the static paraboloidal metric. -/
lemma covariantRiemann_sigmaphisigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      -(deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 /
        (2 * S.metricFn (radialCoord x))) := by
  rw [covariantRiemann_apply, riemann_sigmaphisigmaphi S x hx hcont hd hf, gComp_sigmasigma]
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  field_simp [hx.1, hσ]
  ring

/-- `R_{τφτφ}` equals `σ² - σ²τ² f - σ⁴/A²` for the static paraboloidal metric. -/
lemma covariantRiemann_tauphitauphi (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      radialCoord x ^ 2 - radialCoord x ^ 2 * polarAngle x ^ 2 * S.metricFn (radialCoord x) -
        radialCoord x ^ 4 * (S.scale x)⁻¹ := by
  rw [covariantRiemann_apply, riemann_tauphitauphi S x hx hcont hd hf, gComp_tautau]
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  field_simp [hx.2.1, hτ]

/-!

## B. The components that mix the axial indices

The scale `A² = σ² + τ²` couples `σ` and `τ`, so the two components whose pairs differ but which
both carry `φ` in each pair survive the lowering.

-/

/-- `R_{σφτφ} = -στ + σ³τ/A²` for the static paraboloidal metric. -/
lemma covariantRiemann_sigmaphitauphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      -(radialCoord x * polarAngle x) + radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹ := by
  rw [covariantRiemann_apply, riemann_sigmaphitauphi S x hx hcont hd hf, gComp_sigmasigma]
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  field_simp [hx.1, hτ]
  ring

/-- `R_{τφσφ} = -2στ³/A² + στ - σ³τ/A²` for the static paraboloidal metric. -/
lemma covariantRiemann_tauphisigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      -(2 * radialCoord x * polarAngle x ^ 3 * (S.scale x)⁻¹) +
        radialCoord x * polarAngle x - radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹ := by
  rw [covariantRiemann_apply, riemann_tauphisigmaphi S x hx hcont hd hf, gComp_tautau]
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  field_simp [hx.2.1, hσ]

/-!

## C. The fourteen patterns of vanishing components

The representative for each unordered pair of distinct index pairs, in the orientation with the
first index of each pair smaller than the second. The mixed component vanishes because its two
derivatives either vanish or hit a symbol the table has no entry for, and because every surviving
connection product carries such a symbol.

-/

/-- `R_{tσtτ} = 0`: the index pairs `tσ|tτ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tsigmattau (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
            (eventually_metricFn_ne S hx hcont)]
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tσtφ} = 0`: the index pairs `tσ|tφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tsigmatphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_ttsigma_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
            (eventually_metricFn_ne S hx hcont)]
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tσστ} = 0`: the index pairs `tσ|στ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tsigmasigmatau (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tσσφ} = 0`: the index pairs `tσ|σφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tsigmasigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tστφ} = 0`: the index pairs `tσ|τφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tsigmatauphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tτtφ} = 0`: the index pairs `tτ|tφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_ttautphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tτστ} = 0`: the index pairs `tτ|στ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_ttausigmatau (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tτσφ} = 0`: the index pairs `tτ|σφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_ttausigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tττφ} = 0`: the index pairs `tτ|τφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_ttautauphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tφστ} = 0`: the index pairs `tφ|στ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tphisigmatau (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tφσφ} = 0`: the index pairs `tφ|σφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tphisigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{tφτφ} = 0`: the index pairs `tφ|τφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tphitauphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_sigmatt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{στσφ} = 0`: the index pairs `στ|σφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_sigmatausigmaphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_tausigmatau_any S x hx]
      | rw [deriv_christoffel_tautautau_any S x hx]
      | rw [deriv_christoffel_tauphiphi_any S x hx]
      | rw [deriv_christoffel_sigmatautau_any S x hf]
      | rw [deriv_christoffel_sigmaphiphi_any S x hf]
      | rw [deriv_christoffel_phisigmaphi_any S x hx]
      | rw [deriv_christoffel_phitauphi_any S x hx]
      | rw [deriv_christoffel_tausigmatau_symm S x]
      | rw [deriv_christoffel_phisigmaphi_symm S x]
      | rw [deriv_christoffel_phitauphi_symm S x]
    repeat first
      | (rw [SpaceTime.deriv_congr_nhds _
            (eventual_christoffel_eq S x hx hcont hd _ _ _)];
         simp (config := { failIfUnchanged := false }) [christoffel])
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{σττφ} = 0`: the index pairs `στ|τφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_sigmatautauphi (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_tausigmatau_any S x hx]
      | rw [deriv_christoffel_tautautau_any S x hx]
      | rw [deriv_christoffel_tauphiphi_any S x hx]
      | rw [deriv_christoffel_sigmatautau_any S x hf]
      | rw [deriv_christoffel_sigmaphiphi_any S x hf]
      | rw [deriv_christoffel_phisigmaphi_any S x hx]
      | rw [deriv_christoffel_phitauphi_any S x hx]
      | rw [deriv_christoffel_tausigmatau_symm S x]
      | rw [deriv_christoffel_phisigmaphi_symm S x]
      | rw [deriv_christoffel_phitauphi_symm S x]
    repeat first
      | (rw [SpaceTime.deriv_congr_nhds _
            (eventual_christoffel_eq S x hx hcont hd _ _ _)];
         simp (config := { failIfUnchanged := false }) [christoffel])
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
