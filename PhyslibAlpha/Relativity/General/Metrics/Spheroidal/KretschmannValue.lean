/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.CovariantRiemann
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Derivatives
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.CovariantRiemann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Value of the Kretschmann scalar of the static spheroidal metric

The Kretschmann scalar of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² +
a² sinh²ξ sin²η dφ²`, in terms of the profile and its first two derivatives.

## i. Overview

`SpheroidalMetric.kretschmann_eq` writes the scalar as a sum over the four covariant indices of a
diagonal weight times the square of a covariant Riemann component. The covariant components of the
chart are the seven values of `Spheroidal/CovariantRiemann.lean`, and the fourteen patterns of
that file are the only ones that vanish; every other index quadruple repeats an index inside a
pair.

Section A records the neighbourhood facts the algebraic symmetries of the curvature need. The
orientations of the covariant components, and the vanishing of a component whose pair repeats an
index, are the chart independent index algebra of `Metrics/CovariantRiemann.lean`, which this file
reuses instead of repeating. Section B collapses the sum: each of the six components whose index
pairs agree survives in four orientations and `R_{ξφηφ}`, whose index pairs are distinct, in eight,
which gives the scalar as a sum of seven weighted squares. The collapse is carried out one chart
direction at a time: the four lemmas `kretschmann_row_t`, `kretschmann_row_r`, `kretschmann_row_h`
and `kretschmann_row_p` give the contribution of the four values of the first index, and
`kretschmann_eq_seven` adds them. Section C substitutes the seven values.

## ii. Key results

- `SpheroidalMetric.regular_mem_nhds` : the regular chart is a neighbourhood of each of its
        points.
- `SpheroidalMetric.kretschmann_eq_seven` : the Kretschmann scalar as a sum of the seven
  nonvanishing components squared, weighted by the inverse metric.
- `SpheroidalMetric.kretschmann_value` : the same sum with the seven component values substituted.

## iii. Table of contents

- A. The regular chart and repeated indices
- B. The scalar as a sum of weighted squares
- C. The value of the Kretschmann scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-! The four chart directions, written short so that the statements below stay on one line. -/

local notation "idxT" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "idxR" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "idxH" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "idxP" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

/-!

## A. The regular chart and repeated indices

The algebraic symmetries of `CoordinateMetric.covariantRiemannComp` ask for a `C²` metric on a
neighbourhood of the point, and the spheroidal chart is regular on `S.regular`.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.eventually_regular`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The regular chart of the metric is a neighbourhood of each of its points. -/
lemma regular_mem_nhds (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) : S.regular ∈ nhds x := by
  have hf : ContinuousAt (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    ContinuousAt.comp hcont (contDiffAt_coord (Sum.inr 0) 2 x).continuousAt
  have hs : ContinuousAt (fun y : SpaceTime 3 => S.scale y) x :=
    (contDiffAt_two_scale S x).continuousAt
  have ha : ContinuousAt (fun y : SpaceTime 3 => S.axialScale y) x :=
    (contDiffAt_two_axialScale S x).continuousAt
  exact (hf.eventually_ne hx.1).and ((hs.eventually_ne hx.2.1).and (ha.eventually_ne hx.2.2))

/-! The six orientations whose value is stated in another orientation of the same index class. -/

/-- The square of `R_{tξtη}` vanishes. -/
private lemma zero_trth (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxH ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxT idxR idxT idxH,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxT idxT idxH,
    covariantRiemann_xitetat S x hx hcont hd hf hf']
  ring

/-- The square of `R_{tξξη}` vanishes. -/
private lemma zero_trrh (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxH ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxR idxH,
    covariantRiemann_txietaxi S x hx hcont hd hf]
  ring

/-- The square of `R_{tξtφ}` vanishes. -/
private lemma zero_trtp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxT idxR idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxR idxT idxT idxP,
    covariantRiemann_xitphit S x hx hcont hd hf hf']
  ring

/-- The square of `R_{tξξφ}` vanishes. -/
private lemma zero_trrp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxR idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxR idxR idxP,
    covariantRiemann_txiphixi S x hx hcont hd hf]
  ring

/-- The square of `R_{tηtφ}` vanishes. -/
private lemma zero_thtp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_first hdom hgC2 idxT idxH idxT idxP,
    S.toCoordinateMetric.covariantRiemannComp_skew_last x idxH idxT idxT idxP,
    covariantRiemann_etatphit S x hx hcont hd hf]
  ring

/-- The square of `R_{tηηφ}` vanishes. -/
private lemma zero_thhp (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxH idxP ^ 2 = 0 := by
  rw [S.toCoordinateMetric.covariantRiemannComp_skew_last x idxT idxH idxH idxP,
    covariantRiemann_tetapheta S x hx hcont hd hf]
  ring

/-!

## B. The scalar as a sum of weighted squares

The four-index sum of `kretschmann_eq` is split by its first index into the contributions of the
four chart directions, and each contribution is collapsed on its own. A component whose index pairs
agree enters a row in the two orientations of its second pair, and `R_{ξφηφ}` enters the rows of
`ξ`, `η` and `φ` in the two, two and four orientations of its two pairs.

-/

/-- The contribution of the time direction: each of the three components `R_{tξtξ}`, `R_{tηtη}`
and `R_{tφtφ}` enters with its two orientations, so each square appears twice. -/
private lemma kretschmann_row_t (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxT idxT * S.ginvComp x σ σ * S.ginvComp x μ μ * S.ginvComp x ν ν *
          S.toCoordinateMetric.covariantRiemannComp x idxT σ μ ν ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxR idxR *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxR) ^ 2 +
          (S.ginvComp x idxT idxT * S.ginvComp x idxH idxH *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxH) ^ 2 +
          (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP) ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last,
    zero_trth S x hx hcont hd hf hf' hdom hgC2, zero_trrh S x hx hcont hd hf,
    zero_trtp S x hx hcont hd hf hf' hdom hgC2, zero_trrp S x hx hcont hd hf,
    zero_thtp S x hx hcont hd hf hdom hgC2, zero_thhp S x hx hcont hd hf,
    covariantRiemann_txietaphi S x hx hcont hd hf, covariantRiemann_tetaxieta S x hx hcont hd hf,
    covariantRiemann_tetaxiphi S x hx hcont hd hf, covariantRiemann_tphixieta S x hx hcont hd hf,
    covariantRiemann_tphixiphi S x hx hcont hd hf, covariantRiemann_tphietaphi S x hx hcont hd hf,
    ginvComp_tt, ginvComp_rr,
    ginvComp_thetatheta, ginvComp_phiphi,
    sq_trrt S.toCoordinateMetric x, sq_trht S.toCoordinateMetric x,
    sq_trhr S.toCoordinateMetric x, sq_trpt S.toCoordinateMetric x,
    sq_trpr S.toCoordinateMetric x, sq_trph S.toCoordinateMetric x,
    sq_thtr S.toCoordinateMetric x hdom hgC2, sq_thrt S.toCoordinateMetric x hdom hgC2,
    sq_thht S.toCoordinateMetric x, sq_thhr S.toCoordinateMetric x,
    sq_thpt S.toCoordinateMetric x, sq_thpr S.toCoordinateMetric x,
    sq_thph S.toCoordinateMetric x, sq_tptr S.toCoordinateMetric x hdom hgC2,
    sq_tpth S.toCoordinateMetric x hdom hgC2, sq_tprt S.toCoordinateMetric x hdom hgC2,
    sq_tpht S.toCoordinateMetric x hdom hgC2, sq_tphr S.toCoordinateMetric x,
    sq_tppt S.toCoordinateMetric x, sq_tppr S.toCoordinateMetric x,
    sq_tpph S.toCoordinateMetric x]
  ring

/-- The contribution of the radial direction: the three components `R_{tξtξ}`, `R_{ξηξη}` and
`R_{ξφξφ}` enter with two orientations each, and `R_{ξφηφ}` with the two orientations of its
first pair. -/
private lemma kretschmann_row_r (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxR idxR * S.ginvComp x σ σ * S.ginvComp x μ μ * S.ginvComp x ν ν *
          S.toCoordinateMetric.covariantRiemannComp x idxR σ μ ν ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxR idxR *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxR) ^ 2 +
          (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxH) ^ 2 +
          (S.ginvComp x idxR idxR * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxP) ^ 2) +
        2 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
          (S.ginvComp x idxP idxP) ^ 2 *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last,
    zero_trth S x hx hcont hd hf hf' hdom hgC2, zero_trrh S x hx hcont hd hf,
    zero_trtp S x hx hcont hd hf hf' hdom hgC2, zero_trrp S x hx hcont hd hf,
    covariantRiemann_txietaphi S x hx hcont hd hf, covariantRiemann_tetaxieta S x hx hcont hd hf,
    covariantRiemann_tetaxiphi S x hx hcont hd hf, covariantRiemann_tphixieta S x hx hcont hd hf,
    covariantRiemann_tphixiphi S x hx hcont hd hf, covariantRiemann_xietaxiphi S x hx hcont hd hf,
    covariantRiemann_xietaetaphi S x hx hcont hd hf, ginvComp_tt,
    ginvComp_rr, ginvComp_thetatheta,
    ginvComp_phiphi, sq_rttr S.toCoordinateMetric x hdom hgC2,
    sq_rtth S.toCoordinateMetric x hdom hgC2, sq_rttp S.toCoordinateMetric x hdom hgC2,
    sq_rtrt S.toCoordinateMetric x hdom hgC2, sq_rtrh S.toCoordinateMetric x hdom hgC2,
    sq_rtrp S.toCoordinateMetric x hdom hgC2, sq_rtht S.toCoordinateMetric x hdom hgC2,
    sq_rthr S.toCoordinateMetric x hdom hgC2, sq_rthp S.toCoordinateMetric x hdom hgC2,
    sq_rtpt S.toCoordinateMetric x hdom hgC2, sq_rtpr S.toCoordinateMetric x hdom hgC2,
    sq_rtph S.toCoordinateMetric x hdom hgC2, sq_rhtr S.toCoordinateMetric x hdom hgC2,
    sq_rhth S.toCoordinateMetric x hdom hgC2, sq_rhtp S.toCoordinateMetric x hdom hgC2,
    sq_rhrt S.toCoordinateMetric x hdom hgC2, sq_rhht S.toCoordinateMetric x hdom hgC2,
    sq_rhhr S.toCoordinateMetric x, sq_rhpt S.toCoordinateMetric x hdom hgC2,
    sq_rhpr S.toCoordinateMetric x, sq_rhph S.toCoordinateMetric x,
    sq_rptr S.toCoordinateMetric x hdom hgC2, sq_rpth S.toCoordinateMetric x hdom hgC2,
    sq_rptp S.toCoordinateMetric x hdom hgC2, sq_rprt S.toCoordinateMetric x hdom hgC2,
    sq_rprh S.toCoordinateMetric x hdom hgC2, sq_rpht S.toCoordinateMetric x hdom hgC2,
    sq_rphr S.toCoordinateMetric x hdom hgC2, sq_rppt S.toCoordinateMetric x hdom hgC2,
    sq_rppr S.toCoordinateMetric x, sq_rpph S.toCoordinateMetric x]
  ring

/-- The contribution of the polar direction: the three components `R_{tηtη}`, `R_{ξηξη}` and
`R_{ηφηφ}` enter with two orientations each, and `R_{ξφηφ}` with the two orientations of its
second pair. -/
private lemma kretschmann_row_h (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxH idxH * S.ginvComp x σ σ * S.ginvComp x μ μ * S.ginvComp x ν ν *
          S.toCoordinateMetric.covariantRiemannComp x idxH σ μ ν ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxH idxH *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxH) ^ 2 +
          (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxH idxR idxH) ^ 2 +
          (S.ginvComp x idxH idxH * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxP) ^ 2) +
        2 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
          (S.ginvComp x idxP idxP) ^ 2 *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last,
    zero_trth S x hx hcont hd hf hf' hdom hgC2, zero_trrh S x hx hcont hd hf,
    zero_thtp S x hx hcont hd hf hdom hgC2, zero_thhp S x hx hcont hd hf,
    covariantRiemann_txietaphi S x hx hcont hd hf, covariantRiemann_tetaxieta S x hx hcont hd hf,
    covariantRiemann_tetaxiphi S x hx hcont hd hf, covariantRiemann_tphixieta S x hx hcont hd hf,
    covariantRiemann_tphietaphi S x hx hcont hd hf, covariantRiemann_xietaxiphi S x hx hcont hd hf,
    covariantRiemann_xietaetaphi S x hx hcont hd hf, ginvComp_tt,
    ginvComp_rr, ginvComp_thetatheta,
    ginvComp_phiphi, sq_httr S.toCoordinateMetric x hdom hgC2,
    sq_htth S.toCoordinateMetric x hdom hgC2, sq_http S.toCoordinateMetric x hdom hgC2,
    sq_htrt S.toCoordinateMetric x hdom hgC2, sq_htrh S.toCoordinateMetric x hdom hgC2,
    sq_htrp S.toCoordinateMetric x hdom hgC2, sq_htht S.toCoordinateMetric x hdom hgC2,
    sq_hthr S.toCoordinateMetric x hdom hgC2, sq_hthp S.toCoordinateMetric x hdom hgC2,
    sq_htpt S.toCoordinateMetric x hdom hgC2, sq_htpr S.toCoordinateMetric x hdom hgC2,
    sq_htph S.toCoordinateMetric x hdom hgC2, sq_hrtr S.toCoordinateMetric x hdom hgC2,
    sq_hrth S.toCoordinateMetric x hdom hgC2, sq_hrtp S.toCoordinateMetric x hdom hgC2,
    sq_hrrt S.toCoordinateMetric x hdom hgC2, sq_hrrh S.toCoordinateMetric x hdom hgC2,
    sq_hrrp S.toCoordinateMetric x hdom hgC2, sq_hrht S.toCoordinateMetric x hdom hgC2,
    sq_hrhr S.toCoordinateMetric x hdom hgC2, sq_hrhp S.toCoordinateMetric x hdom hgC2,
    sq_hrpt S.toCoordinateMetric x hdom hgC2, sq_hrpr S.toCoordinateMetric x hdom hgC2,
    sq_hrph S.toCoordinateMetric x hdom hgC2, sq_hptr S.toCoordinateMetric x hdom hgC2,
    sq_hpth S.toCoordinateMetric x hdom hgC2, sq_hptp S.toCoordinateMetric x hdom hgC2,
    sq_hprt S.toCoordinateMetric x hdom hgC2, sq_hprh S.toCoordinateMetric x hdom hgC2,
    sq_hprp S.toCoordinateMetric x hdom hgC2, sq_hpht S.toCoordinateMetric x hdom hgC2,
    sq_hphr S.toCoordinateMetric x hdom hgC2, sq_hppt S.toCoordinateMetric x hdom hgC2,
    sq_hppr S.toCoordinateMetric x hdom hgC2, sq_hpph S.toCoordinateMetric x]
  ring

/-- The contribution of the azimuthal direction: the three components `R_{tφtφ}`, `R_{ξφξφ}` and
`R_{ηφηφ}` enter with two orientations each, and `R_{ξφηφ}` with the four orientations of its
two pairs. -/
private lemma kretschmann_row_p (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxP idxP * S.ginvComp x σ σ * S.ginvComp x μ μ * S.ginvComp x ν ν *
          S.toCoordinateMetric.covariantRiemannComp x idxP σ μ ν ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP) ^ 2 +
          (S.ginvComp x idxR idxR * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxR idxP) ^ 2 +
          (S.ginvComp x idxH idxH * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxH idxP idxH idxP) ^ 2) +
        4 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
          (S.ginvComp x idxP idxP) ^ 2 *
            S.toCoordinateMetric.covariantRiemannComp x idxR idxP idxH idxP ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last,
    zero_trtp S x hx hcont hd hf hf' hdom hgC2, zero_trrp S x hx hcont hd hf,
    zero_thtp S x hx hcont hd hf hdom hgC2, zero_thhp S x hx hcont hd hf,
    covariantRiemann_txietaphi S x hx hcont hd hf, covariantRiemann_tetaxiphi S x hx hcont hd hf,
    covariantRiemann_tphixieta S x hx hcont hd hf, covariantRiemann_tphixiphi S x hx hcont hd hf,
    covariantRiemann_tphietaphi S x hx hcont hd hf, covariantRiemann_xietaxiphi S x hx hcont hd hf,
    covariantRiemann_xietaetaphi S x hx hcont hd hf, ginvComp_tt,
    ginvComp_rr, ginvComp_thetatheta,
    ginvComp_phiphi, sq_pttr S.toCoordinateMetric x hdom hgC2,
    sq_ptth S.toCoordinateMetric x hdom hgC2, sq_pttp S.toCoordinateMetric x hdom hgC2,
    sq_ptrt S.toCoordinateMetric x hdom hgC2, sq_ptrh S.toCoordinateMetric x hdom hgC2,
    sq_ptrp S.toCoordinateMetric x hdom hgC2, sq_ptht S.toCoordinateMetric x hdom hgC2,
    sq_pthr S.toCoordinateMetric x hdom hgC2, sq_pthp S.toCoordinateMetric x hdom hgC2,
    sq_ptpt S.toCoordinateMetric x hdom hgC2, sq_ptpr S.toCoordinateMetric x hdom hgC2,
    sq_ptph S.toCoordinateMetric x hdom hgC2, sq_prtr S.toCoordinateMetric x hdom hgC2,
    sq_prth S.toCoordinateMetric x hdom hgC2, sq_prtp S.toCoordinateMetric x hdom hgC2,
    sq_prrt S.toCoordinateMetric x hdom hgC2, sq_prrh S.toCoordinateMetric x hdom hgC2,
    sq_prrp S.toCoordinateMetric x hdom hgC2, sq_prht S.toCoordinateMetric x hdom hgC2,
    sq_prhr S.toCoordinateMetric x hdom hgC2, sq_prhp S.toCoordinateMetric x hdom hgC2,
    sq_prpt S.toCoordinateMetric x hdom hgC2, sq_prpr S.toCoordinateMetric x hdom hgC2,
    sq_prph S.toCoordinateMetric x hdom hgC2, sq_phtr S.toCoordinateMetric x hdom hgC2,
    sq_phth S.toCoordinateMetric x hdom hgC2, sq_phtp S.toCoordinateMetric x hdom hgC2,
    sq_phrt S.toCoordinateMetric x hdom hgC2, sq_phrh S.toCoordinateMetric x hdom hgC2,
    sq_phrp S.toCoordinateMetric x hdom hgC2, sq_phht S.toCoordinateMetric x hdom hgC2,
    sq_phhr S.toCoordinateMetric x hdom hgC2, sq_phhp S.toCoordinateMetric x hdom hgC2,
    sq_phpt S.toCoordinateMetric x hdom hgC2, sq_phpr S.toCoordinateMetric x hdom hgC2,
    sq_phph S.toCoordinateMetric x hdom hgC2]
  ring

/-- The Kretschmann scalar of the static spheroidal metric as a sum of the seven nonvanishing
covariant components squared: the six components whose index pairs agree enter in the four
orientations of their indices and `R_{ξφηφ}`, whose index pairs are distinct, in the eight
orientations of its two pairs. -/
lemma kretschmann_eq_seven (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT *
          S.ginvComp x idxR idxR *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxR
          idxT idxR) ^ 2 +
        (S.ginvComp x idxT idxT *
          S.ginvComp x idxH idxH *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxH
          idxT idxH) ^ 2 +
        (S.ginvComp x idxT idxT *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxP
          idxT idxP) ^ 2 +
        (S.ginvComp x idxR idxR *
          S.ginvComp x idxH idxH *
        S.toCoordinateMetric.covariantRiemannComp x idxR idxH
          idxR idxH) ^ 2 +
        (S.ginvComp x idxR idxR *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxR idxP
          idxR idxP) ^ 2 +
        (S.ginvComp x idxH idxH *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxH idxP
          idxH idxP) ^ 2) +
      8 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
        (S.ginvComp x idxP idxP) ^ 2 *
        S.toCoordinateMetric.covariantRiemannComp x idxR idxP
          idxH idxP ^ 2) := by
  have hdom : S.toCoordinateMetric.domain ∈ nhds x := regular_mem_nhds S x hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmann_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [kretschmann_row_t S x hx hcont hd hf hf' hdom hgC2,
    kretschmann_row_r S x hx hcont hd hf hf' hdom hgC2,
    kretschmann_row_h S x hx hcont hd hf hf' hdom hgC2,
    kretschmann_row_p S x hx hcont hd hf hf' hdom hgC2]
  ring

/-!

## C. The value of the Kretschmann scalar

-/

/-- The Kretschmann scalar of the static spheroidal metric, with the seven covariant components
replaced by their values. -/
lemma kretschmann_value (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT * S.ginvComp x idxR idxR *
          (deriv (deriv S.metricFn) (radialCoord x) / 2)) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxH idxH *
          (S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) / 2)) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
          (S.a ^ 2 * Real.cosh (radialCoord x) * deriv S.metricFn (radialCoord x) * S.metricFn
        (radialCoord x) * Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2 / 2)) ^ 2 +
        (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
          (-(S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh
        (radialCoord x) ^ 2) - S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a
        ^ 2
        * Real.cosh (radialCoord x) ^ 2 + S.metricFn (radialCoord x) * (S.metricFn (radialCoord
        x))⁻¹ * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * (S.scale
        x)⁻¹ + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 * S.a ^ 2 * deriv
        S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (1
        / 2)
        - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh
        (radialCoord x) * Real.cosh (radialCoord x))) ^ 2 +
        (S.ginvComp x idxR idxR * S.ginvComp x idxP idxP *
          (-(S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.sinh
        (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2) - S.metricFn (radialCoord x) *
        (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin
        (polarAngle x) ^ 2 + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ * S.a ^
        4 *
        Real.sinh (radialCoord x) ^ 2 * Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x)
        ^ 4
        * (S.axialScale x)⁻¹ + S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ ^ 2 *
        S.a
        ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh
        (radialCoord
        x) * Real.sin (polarAngle x) ^ 2 * (1 / 2) - (S.metricFn (radialCoord x))⁻¹ * S.a ^ 2 *
        deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2)) ^ 2 +
        (S.ginvComp x idxH idxH * S.ginvComp x idxP idxP *
          (S.scale x * S.a ^ 4 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 *
        Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^ 2 - S.scale x * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ *
        Real.cosh (radialCoord x) ^ 2 * S.metricFn (radialCoord x) + S.scale x * S.a ^ 4 *
        Real.sinh (radialCoord x) ^ 4 * Real.cos (polarAngle
        x) ^ 2 * Real.sin (polarAngle x) ^ 2 * (S.scale x)⁻¹ * (S.axialScale x)⁻¹ - S.scale x ^
        2 *
        S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.cos (polarAngle x) ^ 2 * (S.scale x)⁻¹ ^
        2 +
        S.scale x ^ 2 * S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2 *
        (S.scale x)⁻¹ ^ 2)) ^ 2) +
      8 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
        (S.ginvComp x idxP idxP) ^ 2 *
        (-(S.a ^ 4 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 3 * Real.cos (polarAngle x) / S.scale x)) ^ 2) := by
  rw [kretschmann_eq_seven S x hx hcont hd hf hf' hc2]
  simp only [covariantRiemann_ttrtr S x hx hcont hd hf hf',
    covariantRiemann_tthetattheta S x hx hcont hd hf,
    covariantRiemann_tphitphi S x hx hcont hd hf,
    covariantRiemann_xietaxieta S x hx hcont hd hf,
    covariantRiemann_xiphixiphi S x hx hcont hd hf,
    covariantRiemann_etaphietaphi S x hx hcont hd hf,
    covariantRiemann_xiphietaphi S x hx hcont hd hf]

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
