/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Metrics.Hyperbolic.Kretschmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The covariant Riemann components of the static hyperboloidal chart

The seven nonvanishing covariant components of the chart, and the fourteen patterns of vanishing
components whose two index pairs are distinct.

## i. Overview

A covariant component `R_{ρσμν}` of the static hyperboloidal chart pairs the index set `{ρ, σ}` with
the index set `{μ, ν}`. The metric is diagonal, so the covariant component is the mixed component of
`Hyperbolic/RiemannCurv.lean` multiplied by the single diagonal entry `g_{ρρ}`, as recorded in
`Hyperbolic/Kretschmann.lean`.

Section A evaluates the seven nonvanishing components. For the time pair the profile cancels between
`g_tt = -f` and the `f` in the denominator of the mixed component, and the value is stated in terms
of the profile alone. For the spatial pairs the value is the mixed component divided by the profile
in the radial slot `μ` and multiplied by the angular scale `A²` in the slot `ν`.

Every other component vanishes: section B records one representative for each of the fourteen pairs
of distinct index pairs, in the orientation with the pairs increasing.

## ii. Key results

- `HyperbolicMetric.covariantRiemann_trtr`, `covariantRiemann_tthetathetat`,
  `covariantRiemann_tphitphit` : the three components whose time slot is paired with each of the
  other directions.
- `HyperbolicMetric.covariantRiemann_rthetar`, `covariantRiemann_rphirph`,
  `covariantRiemann_thetaphithetaphi`, `covariantRiemann_rphietaphi` : the four spatial components,
  including the mixed `R_{μφνφ}`.
- `HyperbolicMetric.covariantRiemann_zero_trtth` and its thirteen companions : the vanishing of one
  representative per pair of distinct index pairs.

## iii. Table of contents

- A. The seven nonvanishing components
- B. The fourteen patterns of vanishing components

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

namespace Metrics.Hyperbolic

namespace HyperbolicMetric

/-!

## A. The seven nonvanishing components

Each is the lowering of a mixed component with the diagonal metric:
`R_{ρσρσ} = g_{ρρ} R^ρ_{σρσ}`.

-/

/-- `R_{tμtμ} = f''/2` for the static hyperboloidal metric. -/
lemma covariantRiemann_trtr (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      deriv (deriv S.metricFn) (radialCoord x) / 2 := by
  rw [covariantRiemann_apply, riemann_ttrtr S x hx hcont hd hf hf', gComp_tt]
  field_simp [hx.1]

/-- `R_{tνtν} = a² f f' cosh μ sinh μ/2` for the static hyperboloidal metric. -/
lemma covariantRiemann_tthetathetat (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
        Real.cosh (radialCoord x) * Real.sinh (radialCoord x) / 2 := by
  rw [covariantRiemann_apply, riemann_tthetattheta S x hx hcont hd hf, gComp_tt]
  ring

/-- `R_{tφtφ} = a² f f' cosh μ sinh μ sin²ν/2` for the static hyperboloidal metric. -/
lemma covariantRiemann_tphitphit (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
        Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2 / 2 := by
  rw [covariantRiemann_apply, riemann_tphitphi S x hx hcont hd hf, gComp_tt]
  ring

/-- `R_{μνμν}` for the static hyperboloidal metric: the lowering of `R^μ_{νμν}`. -/
lemma covariantRiemann_rthetar (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      (-(S.a ^ 2 *
            (deriv S.metricFn (radialCoord x) *
                (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) +
              S.metricFn (radialCoord x) *
                (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2))) +
          (-(-deriv S.metricFn (radialCoord x) / (2 * S.metricFn (radialCoord x)) *
                (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
                  Real.cosh (radialCoord x))) +
            S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
                Real.cosh (radialCoord x) *
              (S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) /
                S.scale x))) /
        S.metricFn (radialCoord x) := by
  rw [covariantRiemann_apply, riemann_rthetartheta S x hx hcont hd hf, gComp_rr]
  ring

/-- `R_{μφμφ}` for the static hyperboloidal metric: the lowering of `R^μ_{φμφ}`. -/
lemma covariantRiemann_rphirph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      (-(S.a ^ 2 * (deriv S.metricFn (radialCoord x) *
                (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
                  Real.sin (polarAngle x) ^ 2) +
              S.metricFn (radialCoord x) *
                ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
                  Real.sin (polarAngle x) ^ 2))) +
        (-(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x))) *
            (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
              Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) -
        (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) *
          (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
            Real.sin (polarAngle x) ^ 2) / S.axialScale x)) /
        S.metricFn (radialCoord x) := by
  rw [covariantRiemann_apply, riemann_rphirphi S x hx hcont hd hf, gComp_rr]
  ring

/-- `R_{νφνφ}` for the static hyperboloidal metric: the lowering of `R^ν_{φνφ}`. -/
lemma covariantRiemann_thetaphithetaphi (S : HyperbolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.scale x *
        (((-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
              S.scale x) -
            S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
                (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
              (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
          S.scale x ^ 2 -
          S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x *
            (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
              Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2) +
        S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) / S.scale x *
          (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.scale x) +
        S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.scale x *
          (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.axialScale x)) := by
  rw [covariantRiemann_apply, riemann_thetaphithetaphi S x hx hcont hd hf, gComp_thetatheta]

/-- `R_{μφνφ}` for the static hyperboloidal metric: the lowering of `R^μ_{φνφ}`. -/
lemma covariantRiemann_rphietaphi (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      (-(S.a ^ 2 * (S.metricFn (radialCoord x) *
            (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) +
        (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x))) *
          (-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
              Real.cos (polarAngle x)) / S.scale x)) -
        (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) *
          (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
              Real.cos (polarAngle x)) / S.axialScale x)) /
        S.metricFn (radialCoord x) := by
  rw [covariantRiemann_apply, riemann_rphietaphi S x hx hcont hd hf, gComp_rr]
  ring

/-!

## B. The fourteen patterns of vanishing components

The representative for each unordered pair of distinct index pairs, in the orientation with the
first index of each pair smaller than the second. The mixed component vanishes because its two
derivatives either vanish or hit a symbol the table has no entry for, and because every surviving
connection product carries such a symbol.

-/

/-- `R_{tσtτ} = 0`: the index pairs `tσ|tτ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_trtth (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
            (eventually_metricFn_ne S hx hcont)]
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_trtph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_ttr_any S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
            (eventually_metricFn_ne S hx hcont)]
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_trrth (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_trrph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_trthph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tthtph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tthrth (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tthrph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tththph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tphrth (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tphrph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_tphthph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_rtt_any S x 0 hf hf' (eventual_metricFn_diff S hd)]
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta S x hx hcont hd]
      | rw [deriv_christoffel_ttr_symm S x 0]
      | rw [deriv_christoffel_thetather_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphir_symm S x hx hcont hd]
      | rw [deriv_christoffel_phiphitheta_symm S x]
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
lemma covariantRiemann_zero_rthrph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]

/-- `R_{σττφ} = 0`: the index pairs `στ|τφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_rththph (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
      | rw [deriv_christoffel_thetather S x hx hcont hd]
      | rw [deriv_christoffel_thetathetatheta S x hx hcont hd]
      | rw [deriv_christoffel_thetaphiphi S x hx hcont hd]
      | rw [deriv_christoffel_rthetatheta S x hx hcont hd]
      | rw [deriv_christoffel_rphiphi S x hx hcont hd]
      | rw [deriv_christoffel_phiphir S x hx hcont hd]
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
    try field_simp [hx.1, hx.2.1, hx.2.2]
    all_goals (try ring_nf)
  rw [hz, mul_zero]


end HyperbolicMetric

end Metrics.Hyperbolic

end GeneralRelativity
