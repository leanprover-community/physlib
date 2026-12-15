/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.CovariantRiemann
public import PhyslibAlpha.Relativity.General.Metrics.Hyperbolic.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Hyperbolic.KretschmannReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Value of the Kretschmann scalar of the static hyperboloidal metric

The Kretschmann scalar of `g = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν² +
a² cosh²μ sin²ν dφ²`, in terms of the profile and its first two derivatives.

## i. Overview

`HyperbolicMetric.kretschmann_eq` writes the scalar as a sum over the four covariant indices of a
diagonal weight times the square of a covariant Riemann component. The covariant components of the
chart are the seven values of `Hyperbolic/KretschmannReduction.lean`, and the fourteen patterns of
that file are the only ones that vanish; every other index quadruple repeats an index inside a pair.

The six components whose index pairs agree each enter in the four orientations of their indices,
and the mixed component `R_{μφνφ}`, whose two pairs are distinct, enters in the eight orientations
of its two pairs. The scalar is therefore a sum of seven weighted squares.

Section A records the neighbourhood facts the algebraic symmetries of the curvature need. The
orientations of the covariant components, and the vanishing of a component whose pair repeats an
index, are the chart independent index algebra of `Metrics/CovariantRiemann.lean`, which this file
reuses instead of repeating. Section B splits
the sum by its first index, collapses the contribution of each chart direction on its own, and
collects the four back into the seven weighted squares. Section C substitutes the seven values.

## ii. Key results

- `HyperbolicMetric.contDiffAt_two_gComp` : the metric components are twice continuously
  differentiable at a regular point where the profile is.
- `HyperbolicMetric.kretschmann_eq_seven` : the Kretschmann scalar as a sum of the seven
  nonvanishing components squared, weighted by the inverse metric.
- `HyperbolicMetric.kretschmann_value` : the same sum with the seven component values substituted.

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
open scoped SpaceTime

namespace Metrics.Hyperbolic

namespace HyperbolicMetric

/-! The four chart directions, written short so that the statements below stay on one line. -/

local notation "idxT" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "idxR" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "idxH" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "idxP" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

/-!

## A. The regular chart and repeated indices

The algebraic symmetries of `CoordinateMetric.covariantRiemannComp` ask for a `C²` metric on a
neighbourhood of the point, and the hyperboloidal chart is regular on `S.regular`.

-/

/-- The regular chart of the metric is a neighbourhood of each of its points. -/
lemma regular_mem_nhds (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) : S.regular ∈ nhds x :=
  eventually_regular S hx hcont

/-- The component functions of the metric are twice continuously differentiable at a regular point
where the profile is. -/
lemma contDiffAt_two_gComp (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.gComp y i j) x := by
  have hμ : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => radialCoord y) x := by
    have h : (fun y : SpaceTime 3 => radialCoord y) = fun y => y (Sum.inr 0) := rfl
    rw [h]
    exact (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).contDiff.contDiffAt
  have hν : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => polarAngle y) x := by
    have h : (fun y : SpaceTime 3 => polarAngle y) = fun y => y (Sum.inr 1) := rfl
    rw [h]
    exact (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).contDiff.contDiffAt
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    hc2.comp x hμ
  have hcosh : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.cosh (radialCoord y)) x :=
    Real.contDiff_cosh.contDiffAt.comp x hμ
  have hsin : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => Real.sin (polarAngle y)) x :=
    Real.contDiff_sin.contDiffAt.comp x hν
  have hscale : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x := by
    have h : (fun y : SpaceTime 3 => S.scale y) =
        fun y => S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 - Real.sin (polarAngle y) ^ 2) :=
      rfl
    rw [h]
    exact ContDiffAt.mul contDiffAt_const ((hcosh.pow 2).sub (hsin.pow 2))
  have haxial : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x := by
    have h : (fun y : SpaceTime 3 => S.axialScale y) =
        fun y => S.a ^ 2 * (Real.cosh (radialCoord y) ^ 2 * Real.sin (polarAngle y) ^ 2) :=
      rfl
    rw [h]
    exact ContDiffAt.mul contDiffAt_const ((hcosh.pow 2).mul (hsin.pow 2))
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gComp, spatialDiag, Sum.elim_inl, Sum.elim_inr, reduceIte, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | exact contDiffAt_const
      | exact hf.neg
      | exact hf.inv hx.1
      | exact hscale
      | exact haxial

/-!

## B. The scalar as a sum of weighted squares

-/

/-- The contribution of the time direction: each of the three components `R_{trtr}`, `R_{thth}`
and `R_{tptp}` enters with its two orientations, so each square appears twice. -/
private lemma kretschmann_row_t
    (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxT idxT * S.ginvComp x σ σ * S.ginvComp x μ μ *
          S.ginvComp x ν ν * S.toCoordinateMetric.covariantRiemannComp x idxT σ μ ν ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxR idxR *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxR idxT idxR) ^ 2 +
          (S.ginvComp x idxT idxT * S.ginvComp x idxH idxH *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxH idxT idxH) ^ 2 +
          (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP) ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_rr,
    ginvComp_thetatheta, covariantRiemann_zero_trtth S x hx hcont hd hf hf',
    covariantRiemann_zero_trtph S x hx hcont hd hf hf',
    covariantRiemann_zero_trrth S x hx hcont hd hf, covariantRiemann_zero_trrph S x hx hcont hd hf,
    covariantRiemann_zero_trthph S x hx hcont hd hf,
    covariantRiemann_zero_tthtph S x hx hcont hd hf,
    covariantRiemann_zero_tthrth S x hx hcont hd hf,
    covariantRiemann_zero_tthrph S x hx hcont hd hf,
    covariantRiemann_zero_tththph S x hx hcont hd hf,
    covariantRiemann_zero_tphrth S x hx hcont hd hf,
    covariantRiemann_zero_tphrph S x hx hcont hd hf,
    covariantRiemann_zero_tphthph S x hx hcont hd hf, sq_trrt S.toCoordinateMetric x,
    sq_trht S.toCoordinateMetric x, sq_trhr S.toCoordinateMetric x, sq_trpt S.toCoordinateMetric x,
    sq_trpr S.toCoordinateMetric x, sq_trph S.toCoordinateMetric x,
    sq_thtr S.toCoordinateMetric x hdom hgC2, sq_thrt S.toCoordinateMetric x hdom hgC2,
    sq_thht S.toCoordinateMetric x, sq_thhr S.toCoordinateMetric x, sq_thpt S.toCoordinateMetric x,
    sq_thpr S.toCoordinateMetric x, sq_thph S.toCoordinateMetric x,
    sq_tptr S.toCoordinateMetric x hdom hgC2, sq_tpth S.toCoordinateMetric x hdom hgC2,
    sq_tprt S.toCoordinateMetric x hdom hgC2, sq_tpht S.toCoordinateMetric x hdom hgC2,
    sq_tphr S.toCoordinateMetric x, sq_tppt S.toCoordinateMetric x, sq_tppr S.toCoordinateMetric x,
    sq_tpph S.toCoordinateMetric x
    ]
  ring

/-- The contribution of the radial direction: `R_{trtr}`, `R_{rhrh}` and `R_{rprp}` enter with two
orientations each, and `R_{rphp}` with the two orientations of its first pair. -/
private lemma kretschmann_row_r
    (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxR idxR * S.ginvComp x σ σ * S.ginvComp x μ μ *
          S.ginvComp x ν ν * S.toCoordinateMetric.covariantRiemannComp x idxR σ μ ν ^ 2) =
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
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_rr,
    ginvComp_thetatheta, covariantRiemann_zero_trtth S x hx hcont hd hf hf',
    covariantRiemann_zero_trtph S x hx hcont hd hf hf',
    covariantRiemann_zero_trrth S x hx hcont hd hf, covariantRiemann_zero_trrph S x hx hcont hd hf,
    covariantRiemann_zero_trthph S x hx hcont hd hf,
    covariantRiemann_zero_tthrth S x hx hcont hd hf,
    covariantRiemann_zero_tthrph S x hx hcont hd hf,
    covariantRiemann_zero_tphrth S x hx hcont hd hf,
    covariantRiemann_zero_tphrph S x hx hcont hd hf,
    covariantRiemann_zero_rthrph S x hx hcont hd hf,
    covariantRiemann_zero_rththph S x hx hcont hd hf, sq_rttr S.toCoordinateMetric x hdom hgC2,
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
    sq_rppr S.toCoordinateMetric x, sq_rpph S.toCoordinateMetric x
    ]
  ring

/-- The contribution of the angular direction: `R_{thth}`, `R_{rhrh}` and `R_{hphp}` enter with two
orientations each, and `R_{rphp}` with the two orientations of its first pair. -/
private lemma kretschmann_row_h
    (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxH idxH * S.ginvComp x σ σ * S.ginvComp x μ μ *
          S.ginvComp x ν ν * S.toCoordinateMetric.covariantRiemannComp x idxH σ μ ν ^ 2) =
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
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_rr,
    ginvComp_thetatheta, covariantRiemann_zero_trtth S x hx hcont hd hf hf',
    covariantRiemann_zero_trrth S x hx hcont hd hf, covariantRiemann_zero_trthph S x hx hcont hd hf,
    covariantRiemann_zero_tthtph S x hx hcont hd hf,
    covariantRiemann_zero_tthrth S x hx hcont hd hf,
    covariantRiemann_zero_tthrph S x hx hcont hd hf,
    covariantRiemann_zero_tththph S x hx hcont hd hf,
    covariantRiemann_zero_tphrth S x hx hcont hd hf,
    covariantRiemann_zero_tphthph S x hx hcont hd hf,
    covariantRiemann_zero_rthrph S x hx hcont hd hf,
    covariantRiemann_zero_rththph S x hx hcont hd hf, sq_httr S.toCoordinateMetric x hdom hgC2,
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
    sq_hppr S.toCoordinateMetric x hdom hgC2, sq_hpph S.toCoordinateMetric x
    ]
  ring

/-- The contribution of the azimuthal direction: `R_{tptp}`, `R_{rprp}` and `R_{hphp}` enter with
two orientations each, and `R_{rphp}` with the four orientations of its two pairs. -/
private lemma kretschmann_row_p
    (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hdom : S.toCoordinateMetric.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x) :
    (∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxP idxP * S.ginvComp x σ σ * S.ginvComp x μ μ *
          S.ginvComp x ν ν * S.toCoordinateMetric.covariantRiemannComp x idxP σ μ ν ^ 2) =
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
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_rr,
    ginvComp_thetatheta, covariantRiemann_zero_trtph S x hx hcont hd hf hf',
    covariantRiemann_zero_trrph S x hx hcont hd hf, covariantRiemann_zero_trthph S x hx hcont hd hf,
    covariantRiemann_zero_tthtph S x hx hcont hd hf,
    covariantRiemann_zero_tthrph S x hx hcont hd hf,
    covariantRiemann_zero_tththph S x hx hcont hd hf,
    covariantRiemann_zero_tphrth S x hx hcont hd hf,
    covariantRiemann_zero_tphrph S x hx hcont hd hf,
    covariantRiemann_zero_tphthph S x hx hcont hd hf,
    covariantRiemann_zero_rthrph S x hx hcont hd hf,
    covariantRiemann_zero_rththph S x hx hcont hd hf, sq_pttr S.toCoordinateMetric x hdom hgC2,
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
    sq_phph S.toCoordinateMetric x hdom hgC2
    ]
  ring

/-- The Kretschmann scalar of the static hyperboloidal metric as a sum of the seven nonvanishing
covariant components squared: the six components whose index pairs agree enter in the four
orientations of their indices and `R_{μφνφ}`, whose index pairs are distinct, in the eight
orientations of its two pairs. -/
lemma kretschmann_eq_seven (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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

/-- The Kretschmann scalar of the static hyperboloidal metric, with the seven covariant
          components
replaced by their values. -/
lemma kretschmann_value (S : HyperbolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT * S.ginvComp x idxR idxR * (deriv (deriv S.metricFn)
          (radialCoord x) / 2)) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxH idxH * (S.a ^ 2 * S.metricFn
          (radialCoord x) * deriv S.metricFn (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sinh (radialCoord x) / 2)) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP * (S.a ^ 2 * S.metricFn
          (radialCoord x) * deriv S.metricFn (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2 / 2)) ^ 2 +
        (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH * ((-(S.a ^ 2 * (deriv S.metricFn
          (radialCoord x) * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) +
          S.metricFn (radialCoord x) * (Real.cosh (radialCoord x) ^ 2 + Real.sinh
          (radialCoord x) ^ 2))) + (-(-deriv S.metricFn (radialCoord x) / (2 * S.metricFn
          (radialCoord x)) * (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord
          x) * Real.cosh (radialCoord x))) + S.a ^ 2 * S.metricFn (radialCoord x) *
          Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (S.a ^ 2 * Real.sinh
          (radialCoord x) * Real.cosh (radialCoord x) / S.scale x))) / S.metricFn
          (radialCoord x))) ^ 2 +
        (S.ginvComp x idxR idxR * S.ginvComp x idxP idxP * ((-(S.a ^ 2 * (deriv S.metricFn
          (radialCoord x) * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2) + S.metricFn (radialCoord x) * ((Real.cosh
          (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) * Real.sin (polarAngle x) ^
          2))) + (-(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x))) *
          (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh
          (radialCoord x) * Real.sin (polarAngle x) ^ 2)) - (-(S.a ^ 2 * S.metricFn
          (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2)) * (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh
          (radialCoord x) * Real.sin (polarAngle x) ^ 2) / S.axialScale x)) / S.metricFn
          (radialCoord x))) ^ 2 +
        (S.ginvComp x idxH idxH * S.ginvComp x idxP idxP * (S.scale x * (((-(S.a ^ 2 *
          (Real.cosh (radialCoord x) ^ 2 * (Real.cos (polarAngle x) ^ 2 - Real.sin
          (polarAngle x) ^ 2)) * S.scale x) - S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
          (Real.sin (polarAngle x) * Real.cos (polarAngle x))) * (S.a ^ 2 * (2 * Real.sin
          (polarAngle x) * Real.cos (polarAngle x))))) / S.scale x ^ 2 - S.a ^ 2 *
          Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x * (S.a ^ 2 *
          S.metricFn (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord
          x) * Real.sin (polarAngle x) ^ 2) + S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos
          (polarAngle x)) / S.scale x * (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
          Real.sin (polarAngle x) * Real.cos (polarAngle x)) / S.scale x) + S.a ^ 2 *
          (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) * Real.cos (polarAngle
          x)) / S.scale x * (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin
          (polarAngle x) * Real.cos (polarAngle x)) / S.axialScale x)))) ^ 2) +
      8 * (S.ginvComp x idxR idxR * S.ginvComp x idxH idxH *
        (S.ginvComp x idxP idxP) ^ 2 * ((-(S.a ^ 2 * (S.metricFn (radialCoord x) *
          (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * (2 * Real.sin
          (polarAngle x) * Real.cos (polarAngle x))))) + (-(S.a ^ 2 * S.metricFn
          (radialCoord x) * Real.sinh (radialCoord x) * Real.cosh (radialCoord x))) *
          (-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) * Real.cos
          (polarAngle x)) / S.scale x)) - (-(S.a ^ 2 * S.metricFn (radialCoord x) *
          Real.sinh (radialCoord x) * Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^
          2)) * (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
          Real.cos (polarAngle x)) / S.axialScale x)) / S.metricFn (radialCoord x)) ^ 2) := by
  rw [kretschmann_eq_seven S x hx hcont hd hf hf' hc2]
  simp only [covariantRiemann_trtr S x hx hcont hd hf hf',
    covariantRiemann_tthetathetat S x hx hcont hd hf,
    covariantRiemann_tphitphit S x hx hcont hd hf,
    covariantRiemann_rthetar S x hx hcont hd hf,
    covariantRiemann_rphirph S x hx hcont hd hf,
    covariantRiemann_thetaphithetaphi S x hx hcont hd hf,
    covariantRiemann_rphietaphi S x hx hcont hd hf]

end HyperbolicMetric

end Metrics.Hyperbolic

end GeneralRelativity
