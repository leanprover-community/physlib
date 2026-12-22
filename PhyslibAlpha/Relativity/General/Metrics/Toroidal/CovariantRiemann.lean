/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Kretschmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The covariant Riemann components of the static toroidal chart

The seven independent nonvanishing covariant components of the chart, and the fourteen patterns of
vanishing components whose two index pairs are distinct.

## i. Overview

A covariant component `R_{ρσμν}` of the static toroidal chart pairs the index set `{ρ, σ}` with the
index set `{μ, ν}`. Unlike the spherically symmetric chart, the pairs need not agree: the component
`R_{ξφηφ}` is not zero, because the axial index `φ` enters both the angular scale and the axial
scale, and the conformal factor mixes `ξ` and `η`.

The mixed components of `Toroidal/RiemannCurv.lean` therefore split the components into three
groups. The six components whose two pairs agree, `R_{tξtξ}`, `R_{tηtη}`, `R_{tφtφ}`, `R_{ξηξη}`,
`R_{ξφξφ}` and `R_{ηφηφ}`, are the lowering `g_{ρρ} R^ρ_{σρσ}` of the mixed components. The
component `R_{ξφηφ}`, in section B, is the seventh independent one. Every other component vanishes:
section A records one representative for each of the fourteen pairs of distinct index pairs, in the
orientation with the pairs increasing.

## ii. Key results

- `ToroidalMetric.covariantRiemann_txitxi`, `covariantRiemann_tetateta`,
  `covariantRiemann_tphitphi`, `covariantRiemann_xietaxieta`, `covariantRiemann_xiphixiphi`,
  `covariantRiemann_etaphietaphi` : the six components whose two index pairs agree.
- `ToroidalMetric.covariantRiemann_xiphietaphi` : the component `R_{ξφηφ}` whose pairs differ.
- `ToroidalMetric.covariantRiemann_zero_txiteta` and its thirteen companions : the vanishing of one
  representative per pair of distinct index pairs.

## iii. Table of contents

- A. The six components whose index pairs agree
- B. The component `R_{ξφηφ}`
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

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The six components whose index pairs agree

Each is the lowering of a mixed component with the diagonal metric: `R_{ρσρσ} = g_{ρρ} R^ρ_{σρσ}`,
so the value is the mixed one multiplied by a single diagonal entry.

-/

/-- `R_{tξtξ} = f''/2` for the static toroidal metric. -/
lemma covariantRiemann_txitxi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      deriv (deriv S.metricFn) (xiCoord x) / 2 := by
  rw [covariantRiemann_apply, riemann_txitxi S x hx hcont hd hf hf', gComp_tt]
  field_simp [hx.1]

/-- `R_{tηtη} = -a² f f' sinh ξ/(2D³)` for the static toroidal metric. -/
lemma covariantRiemann_tetateta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      -(S.a ^ 2 * S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) *
          Real.sinh (xiCoord x) /
        (2 * conformal x ^ 3)) := by
  rw [covariantRiemann_apply, riemann_tetateta S x hx hcont hd hf, gComp_tt]
  simp only [conformal]
  field_simp [conformal_ne_zero S hx]

/-- `R_{tφtφ} = a² f f' sinh ξ (1 - cosh ξ cos η)/(2D³)` for the static toroidal metric. -/
lemma covariantRiemann_tphitphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      S.a ^ 2 * S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) *
          Real.sinh (xiCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (2 * conformal x ^ 3) := by
  rw [covariantRiemann_apply, riemann_tphitphi S x hx hcont hd hf, gComp_tt]
  simp only [conformal]
  field_simp [conformal_ne_zero S hx]

set_option maxHeartbeats 2000000 in
/-- `R_{ξηξη}` equals `a²(f' D sinh ξ/2 + f(1 - cosh ξ cos η - sinh²ξ))` divided by
`f D⁴`, for the static toroidal metric. -/
lemma covariantRiemann_xietaxieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      S.a ^ 2 * (deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
            conformal x / 2 +
          S.metricFn (xiCoord x) *
            (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x) -
              Real.sinh (xiCoord x) ^ 2)) /
        (S.metricFn (xiCoord x) * conformal x ^ 4) := by
  rw [covariantRiemann_apply, riemann_xietaxieta S x hx hcont hd hf, gComp_xixi]
  simp only [conformal]
  field_simp [hx.1, conformal_ne_zero S hx]

set_option maxHeartbeats 2000000 in
/-- `R_{ξφξφ}` equals `a²(f sinh²ξ(2 - cosh ξ cos η - cos²η) - f' D sinh ξ(1 - cosh ξ cos η)/2)`
divided by `f D⁴`, for the static toroidal metric. -/
lemma covariantRiemann_xiphixiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      S.a ^ 2 * (S.metricFn (xiCoord x) * Real.sinh (xiCoord x) ^ 2 *
            (2 - Real.cosh (xiCoord x) * Real.cos (etaCoord x) -
              Real.cos (etaCoord x) ^ 2) -
          deriv S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
              (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) * conformal x / 2) /
        (S.metricFn (xiCoord x) * conformal x ^ 4) := by
  rw [covariantRiemann_apply, riemann_xiphixiphi S x hx hcont hd hf, gComp_xixi]
  simp only [conformal]
  field_simp [hx.1, conformal_ne_zero S hx]

set_option maxHeartbeats 2000000 in
/-- `R_{ηφηφ}` equals `a² sinh²ξ (1 - cosh ξ cos η)(a²f - D²)` divided by `D⁶`, for the static
toroidal metric. -/
lemma covariantRiemann_etaphietaphi (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.a ^ 2 * Real.sinh (xiCoord x) ^ 2 *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) *
          (S.a ^ 2 * S.metricFn (xiCoord x) - conformal x ^ 2) /
        conformal x ^ 6 := by
  rw [covariantRiemann_apply, riemann_etaphietaphi S x hx hcont hd hf, gComp_etaeta]
  simp only [conformal, scale]
  field_simp [conformal_ne_zero S hx]

/-!

## B. The component `R_{ξφηφ}`

The axial index `φ` occurs once in each pair, so the two pairs are distinct and the component does
not vanish. It is the lowering of `R^ξ_{φηφ}`, and the profile cancels between the two factors.

-/

set_option maxHeartbeats 2000000 in
/-- `R_{ξφηφ}` equals `a² sinh ξ sin η (1 - cosh ξ cos η)` divided by `D⁴`, for the static
toroidal metric. -/
lemma covariantRiemann_xiphietaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.a ^ 2 * Real.sinh (xiCoord x) * Real.sin (etaCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        conformal x ^ 4 := by
  rw [covariantRiemann_apply, riemann_xiphietaphi S x hx hcont hd hf, gComp_xixi]
  field_simp [hx.1]

/-!

## C. The fourteen patterns of vanishing components

The representative for each unordered pair of distinct index pairs, in the orientation with the
first index of each pair smaller than the second. The mixed component vanishes because its two
derivatives either vanish or hit a symbol the table has no entry for, and because every surviving
connection product carries such a symbol.

-/

set_option maxHeartbeats 2000000 in
/-- `R_{tξtη} = 0`: the index pairs `tξ|tη` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_txiteta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_ttxi_any S x hx hcont hd hf hf']
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tξtφ} = 0`: the index pairs `tξ|tφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_txitphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_ttxi_any S x hx hcont hd hf hf']
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tξξη} = 0`: the index pairs `tξ|ξη` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_txixieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tξξφ} = 0`: the index pairs `tξ|ξφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_txixiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tξηφ} = 0`: the index pairs `tξ|ηφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_txietaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tηtφ} = 0`: the index pairs `tη|tφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tetatphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tηξη} = 0`: the index pairs `tη|ξη` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tetaxieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tηξφ} = 0`: the index pairs `tη|ξφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tetaxiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tηηφ} = 0`: the index pairs `tη|ηφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tetaetaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tφξη} = 0`: the index pairs `tφ|ξη` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tphixieta (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tφξφ} = 0`: the index pairs `tφ|ξφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tphixiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{tφηφ} = 0`: the index pairs `tφ|ηφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_tphietaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{ξηξφ} = 0`: the index pairs `ξη|ξφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_xietaxiphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

set_option maxHeartbeats 2000000 in
/-- `R_{ξηηφ} = 0`: the index pairs `ξη|ηφ` differ and every term of the mixed component carries a
symbol the table has no entry for. -/
lemma covariantRiemann_zero_xietaetaphi (S : ToroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x))
    (hd : ∀ᶠ s in nhds (xiCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz : S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)
      (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    repeat first
      | rw [deriv_christoffel_xietaeta S x hx hcont hd hf]
      | rw [deriv_christoffel_of_zero S x hx hcont hd _ _ _ _
          (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf]
    simp (config := { failIfUnchanged := false }) [christoffel]

  rw [hz, mul_zero]

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
