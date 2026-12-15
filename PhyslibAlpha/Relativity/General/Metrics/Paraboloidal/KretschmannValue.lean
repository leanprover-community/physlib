/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.CovariantRiemann
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.KretschmannReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Value of the Kretschmann scalar of the static paraboloidal metric

The Kretschmann scalar of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`, in terms of the
profile and its first two derivatives.

## i. Overview

`ParaboloidalMetric.kretschmann_eq` writes the scalar as a sum over the four covariant indices of a
diagonal weight times the square of a covariant Riemann component. The covariant components of the
chart are the six values of `Paraboloidal/KretschmannReduction.lean` whose index pairs agree,
together with the two axial components `R_{σφτφ}` and `R_{τφσφ}`; the fourteen patterns of that
file are the only ones that vanish, and every other index quadruple repeats an index inside a pair.

The two axial components are equal, because the curvature is symmetric under exchanging its two
index pairs. The scalar therefore collects into seven weighted squares: the six components whose
index pairs agree, each in the four orientations of its indices, and the single axial component in
the eight orientations of its two pairs.

Section A records the neighbourhood facts the algebraic symmetries of the curvature need. The
orientations of the covariant components, and the vanishing of a component whose pair repeats an
index, are the chart independent index algebra of `Metrics/CovariantRiemann.lean`, which this file
reuses instead of repeating. Section B splits the sum by its first index, collapses the
contribution of each chart direction on its own, and collects the four back into the seven weighted
squares. Section C substitutes the seven values.

## ii. Key results

- `ParaboloidalMetric.contDiffAt_two_gComp` : the metric components are twice continuously
  differentiable at a regular point where the profile is.
- `ParaboloidalMetric.kretschmann_eq_eight` : the Kretschmann scalar as a sum of the eight
  nonvanishing components squared, weighted by the inverse metric.
- `ParaboloidalMetric.kretschmann_value` : the same sum with the component values substituted.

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

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-! The four chart directions, written short so that the statements below stay on one line. -/

local notation "idxT" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "idxSigma" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "idxTau" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "idxP" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

/-!

## A. The regular chart and repeated indices

The algebraic symmetries of `CoordinateMetric.covariantRiemannComp` ask for a `C²` metric on a
neighbourhood of the point, and the paraboloidal chart is regular on `S.regular`.

-/

/-- The regular chart of the metric is a neighbourhood of each of its points. -/
lemma regular_mem_nhds (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) : S.regular ∈ nhds x :=
  eventually_regular S hx hcont

/-- The component functions of the metric are twice continuously differentiable at a regular point
where the profile is. -/
lemma contDiffAt_two_gComp (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    ∀ i j, ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.gComp y i j) x := by
  have hσ : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => radialCoord y) x :=
    SpaceTime.contDiffAt_coord (Sum.inr 0) 2 x
  have hτ : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => polarAngle y) x :=
    SpaceTime.contDiffAt_coord (Sum.inr 1) 2 x
  have hf : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.metricFn (radialCoord y)) x :=
    contDiffAt_two_comp_coord S.metricFn x (Sum.inr 0) hc2
  have hscale : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.scale y) x := by
    rw [show S.scale = fun y : SpaceTime 3 => radialCoord y ^ 2 + polarAngle y ^ 2 from rfl]
    exact (hσ.pow 2).add (hτ.pow 2)
  have haxial : ContDiffAt ℝ 2 (fun y : SpaceTime 3 => S.axialScale y) x := by
    rw [show S.axialScale = fun y : SpaceTime 3 => radialCoord y ^ 2 * polarAngle y ^ 2 from rfl]
    exact (hσ.pow 2).mul (hτ.pow 2)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inl,
      Sum.elim_inr, Sum.inr.injEq] <;>
    first
      | exact contDiffAt_const
      | exact hf.neg
      | exact hf.inv hx.1
      | exact hscale
      | exact haxial

/-- The regularity hypotheses shared by the four first-index blocks of the Kretschmann
contraction: the chart region, the profile derivatives and the diagonal metric component
regularity. -/
private structure Regularity (S : ParaboloidalMetric) (x : SpaceTime 3) : Prop where
  hx : x ∈ S.regular
  hcont : ContinuousAt S.metricFn (radialCoord x)
  hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s
  hf : DifferentiableAt ℝ S.metricFn (radialCoord x)
  hfderiv : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)
  hdom : S.toCoordinateMetric.domain ∈ nhds x
  hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => S.toCoordinateMetric.gComp y i j) x

/-- Collect the regularity data of the four Kretschmann blocks, deriving the chart domain and
metric regularity once. -/
private lemma regularityData (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) : Regularity S x where
  hx := hx
  hcont := hcont
  hd := hd
  hf := hf
  hfderiv := hf'
  hdom := regular_mem_nhds S x hx hcont
  hgC2 := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j

/-!

## B. The scalar as a sum of weighted squares

-/

/-- The contribution of the time direction: each of the three components `R_{tσtσ}`, `R_{tτtτ}`
and `R_{tφtφ}` enters with its two orientations, so each square appears twice. -/
private lemma kretschmann_row_t (S : ParaboloidalMetric) (x : SpaceTime 3)
    (h : Regularity S x) :
    (∑ α : Fin 1 ⊕ Fin 3, ∑ β : Fin 1 ⊕ Fin 3, ∑ γ : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxT idxT * S.ginvComp x α α * S.ginvComp x β β *
          S.ginvComp x γ γ * S.toCoordinateMetric.covariantRiemannComp x idxT α β γ ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxSigma idxSigma *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxSigma idxT idxSigma) ^ 2 +
          (S.ginvComp x idxT idxT * S.ginvComp x idxTau idxTau *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxTau idxT idxTau) ^ 2 +
          (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP) ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  obtain ⟨hx, hcont, hd, hf, hf', hdom, hgC2⟩ := h
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_sigmasigma,
    ginvComp_tautau, sq_trrt S.toCoordinateMetric x, sq_trht S.toCoordinateMetric x,
    sq_trhr S.toCoordinateMetric x, sq_trpt S.toCoordinateMetric x, sq_trpr S.toCoordinateMetric x,
    sq_trph S.toCoordinateMetric x, sq_thtr S.toCoordinateMetric x hdom hgC2,
    sq_thrt S.toCoordinateMetric x hdom hgC2, sq_thht S.toCoordinateMetric x,
    sq_thhr S.toCoordinateMetric x, sq_thpt S.toCoordinateMetric x, sq_thpr S.toCoordinateMetric x,
    sq_thph S.toCoordinateMetric x, sq_tptr S.toCoordinateMetric x hdom hgC2,
    sq_tpth S.toCoordinateMetric x hdom hgC2, sq_tprt S.toCoordinateMetric x hdom hgC2,
    sq_tpht S.toCoordinateMetric x hdom hgC2, sq_tphr S.toCoordinateMetric x,
    sq_tppt S.toCoordinateMetric x, sq_tppr S.toCoordinateMetric x, sq_tpph S.toCoordinateMetric x]
  simp only [
    covariantRiemann_zero_tsigmattau S x hx hcont hd hf hf',
    covariantRiemann_zero_tsigmatphi S x hx hcont hd hf hf',
    covariantRiemann_zero_tsigmasigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tsigmasigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_tsigmatauphi S x hx hcont hd hf,
    covariantRiemann_zero_ttautphi S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmatau S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_ttautauphi S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_tphitauphi S x hx hcont hd hf]
  ring

/-- The contribution of the radial direction: `R_{tσtσ}`, `R_{στστ}` and `R_{σφσφ}` enter with two
orientations each, and `R_{σφτφ}` with the two orientations of its first pair. -/
private lemma kretschmann_row_sigma (S : ParaboloidalMetric) (x : SpaceTime 3)
    (h : Regularity S x) :
    (∑ α : Fin 1 ⊕ Fin 3, ∑ β : Fin 1 ⊕ Fin 3, ∑ γ : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxSigma idxSigma * S.ginvComp x α α * S.ginvComp x β β *
          S.ginvComp x γ γ * S.toCoordinateMetric.covariantRiemannComp x idxSigma α β γ ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxSigma idxSigma *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxSigma idxT idxSigma) ^ 2 +
          (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxTau idxSigma idxTau) ^ 2 +
          (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP idxSigma idxP) ^ 2) +
        2 * (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
          (S.ginvComp x idxP idxP) ^ 2 *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP idxTau idxP ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  obtain ⟨hx, hcont, hd, hf, hf', hdom, hgC2⟩ := h
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_sigmasigma,
    ginvComp_tautau, sq_rttr S.toCoordinateMetric x hdom hgC2,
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
  simp only [
    covariantRiemann_zero_tsigmattau S x hx hcont hd hf hf',
    covariantRiemann_zero_tsigmatphi S x hx hcont hd hf hf',
    covariantRiemann_zero_tsigmasigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tsigmasigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_tsigmatauphi S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmatau S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_sigmatausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_sigmatautauphi S x hx hcont hd hf]
  ring

/-- The contribution of the polar direction: `R_{tτtτ}`, `R_{στστ}` and `R_{τφτφ}` enter with two
orientations each, and `R_{σφτφ}` with the two orientations of its first pair. -/
private lemma kretschmann_row_tau (S : ParaboloidalMetric) (x : SpaceTime 3)
    (h : Regularity S x) :
    (∑ α : Fin 1 ⊕ Fin 3, ∑ β : Fin 1 ⊕ Fin 3, ∑ γ : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxTau idxTau * S.ginvComp x α α * S.ginvComp x β β *
          S.ginvComp x γ γ * S.toCoordinateMetric.covariantRiemannComp x idxTau α β γ ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxTau idxTau *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxTau idxT idxTau) ^ 2 +
          (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxTau idxSigma idxTau) ^ 2 +
          (S.ginvComp x idxTau idxTau * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxTau idxP idxTau idxP) ^ 2) +
        2 * (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
          (S.ginvComp x idxP idxP) ^ 2 *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP idxTau idxP ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  obtain ⟨hx, hcont, hd, hf, hf', hdom, hgC2⟩ := h
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_sigmasigma,
    ginvComp_tautau, sq_httr S.toCoordinateMetric x hdom hgC2,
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
  simp only [
    covariantRiemann_zero_tsigmattau S x hx hcont hd hf hf',
    covariantRiemann_zero_tsigmasigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tsigmatauphi S x hx hcont hd hf,
    covariantRiemann_zero_ttautphi S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmatau S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_ttautauphi S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tphitauphi S x hx hcont hd hf,
    covariantRiemann_zero_sigmatausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_sigmatautauphi S x hx hcont hd hf]
  ring

/-- The contribution of the azimuthal direction: `R_{tφtφ}`, `R_{σφσφ}` and `R_{τφτφ}` enter with
two orientations each, and `R_{σφτφ}` with the four orientations of its two pairs. -/
private lemma kretschmann_row_p (S : ParaboloidalMetric) (x : SpaceTime 3)
    (h : Regularity S x) :
    (∑ α : Fin 1 ⊕ Fin 3, ∑ β : Fin 1 ⊕ Fin 3, ∑ γ : Fin 1 ⊕ Fin 3,
        S.ginvComp x idxP idxP * S.ginvComp x α α * S.ginvComp x β β *
          S.ginvComp x γ γ * S.toCoordinateMetric.covariantRiemannComp x idxP α β γ ^ 2) =
      2 * ((S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxT idxP idxT idxP) ^ 2 +
          (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP idxSigma idxP) ^ 2 +
          (S.ginvComp x idxTau idxTau * S.ginvComp x idxP idxP *
            S.toCoordinateMetric.covariantRiemannComp x idxTau idxP idxTau idxP) ^ 2) +
        4 * (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
          (S.ginvComp x idxP idxP) ^ 2 *
            S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP idxTau idxP ^ 2) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  obtain ⟨hx, hcont, hd, hf, hf', hdom, hgC2⟩ := h
  simp only [
    self_first S.toCoordinateMetric x hdom hgC2, self_last, ginvComp_tt, ginvComp_sigmasigma,
    ginvComp_tautau, sq_pttr S.toCoordinateMetric x hdom hgC2,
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
  simp only [
    covariantRiemann_zero_tsigmatphi S x hx hcont hd hf hf',
    covariantRiemann_zero_tsigmasigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_tsigmatauphi S x hx hcont hd hf,
    covariantRiemann_zero_ttautphi S x hx hcont hd hf,
    covariantRiemann_zero_ttausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_ttautauphi S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmatau S x hx hcont hd hf,
    covariantRiemann_zero_tphisigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_tphitauphi S x hx hcont hd hf,
    covariantRiemann_zero_sigmatausigmaphi S x hx hcont hd hf,
    covariantRiemann_zero_sigmatautauphi S x hx hcont hd hf]
  ring

/-- The Kretschmann scalar of the static paraboloidal metric as a sum of the seven nonvanishing
covariant components squared: the six components whose index pairs agree enter in the four
orientations of their indices and `R_{σφτφ}`, whose index pairs are distinct, in the eight
orientations of its two pairs. -/
lemma kretschmann_eq_eight (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT *
          S.ginvComp x idxSigma idxSigma *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxSigma
          idxT idxSigma) ^ 2 +
        (S.ginvComp x idxT idxT *
          S.ginvComp x idxTau idxTau *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxTau
          idxT idxTau) ^ 2 +
        (S.ginvComp x idxT idxT *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxT idxP
          idxT idxP) ^ 2 +
        (S.ginvComp x idxSigma idxSigma *
          S.ginvComp x idxTau idxTau *
        S.toCoordinateMetric.covariantRiemannComp x idxSigma idxTau
          idxSigma idxTau) ^ 2 +
        (S.ginvComp x idxSigma idxSigma *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP
          idxSigma idxP) ^ 2 +
        (S.ginvComp x idxTau idxTau *
          S.ginvComp x idxP idxP *
        S.toCoordinateMetric.covariantRiemannComp x idxTau idxP
          idxTau idxP) ^ 2) +
      8 * (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
        (S.ginvComp x idxP idxP) ^ 2 *
        S.toCoordinateMetric.covariantRiemannComp x idxSigma idxP
          idxTau idxP ^ 2) := by
  have h := regularityData S x hx hcont hd hf hf' hc2
  rw [kretschmann_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  rw [kretschmann_row_t S x h, kretschmann_row_sigma S x h,
    kretschmann_row_tau S x h, kretschmann_row_p S x h]
  ring

/-!

## C. The value of the Kretschmann scalar

-/

/-- The Kretschmann scalar of the static paraboloidal metric, with the eight covariant components
replaced by their values. -/
lemma kretschmann_value (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radialCoord x)) :
    kretschmann S x =
      4 * ((S.ginvComp x idxT idxT * S.ginvComp x idxSigma idxSigma *
          deriv (deriv S.metricFn) (radialCoord x) / 2) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxTau idxTau *
          S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
            radialCoord x / 2) ^ 2 +
        (S.ginvComp x idxT idxT * S.ginvComp x idxP idxP *
          S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
            radialCoord x * polarAngle x ^ 2 / 2) ^ 2 +
        (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
          (-1 + radialCoord x ^ 2 * (S.scale x)⁻¹ -
            deriv S.metricFn (radialCoord x) * radialCoord x *
              (S.metricFn (radialCoord x))⁻¹ * (1 / 2))) ^ 2 +
        (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxP idxP *
          -(deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 /
            (2 * S.metricFn (radialCoord x)))) ^ 2 +
        (S.ginvComp x idxTau idxTau * S.ginvComp x idxP idxP *
          (radialCoord x ^ 2 - radialCoord x ^ 2 * polarAngle x ^ 2 *
            S.metricFn (radialCoord x) - radialCoord x ^ 4 * (S.scale x)⁻¹)) ^ 2) +
      8 * (S.ginvComp x idxSigma idxSigma * S.ginvComp x idxTau idxTau *
        (S.ginvComp x idxP idxP) ^ 2 *
        (-(radialCoord x * polarAngle x) +
          radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹) ^ 2) := by
  rw [kretschmann_eq_eight S x hx hcont hd hf hf' hc2]
  simp only [covariantRiemann_tsigmatsigma S x hx hcont hd hf hf',
    covariantRiemann_ttauttau S x hx hcont hd hf,
    covariantRiemann_tphitphi S x hx hcont hd hf,
    covariantRiemann_sigmatausigmatau S x hx hcont hd hf,
    covariantRiemann_sigmaphisigmaphi S x hx hcont hd hf,
    covariantRiemann_tauphitauphi S x hx hcont hd hf,
    covariantRiemann_sigmaphitauphi S x hx hcont hd hf]
  ring


end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
