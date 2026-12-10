/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Linearized.TraceReversed
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# Plane gravitational waves

A plane gravitational wave travelling along the `+z` axis, in the transverse-traceless gauge.

## i. Overview

In the transverse-traceless (TT) gauge a plane gravitational wave travelling along `+z` excites
only the two transverse directions: the `+` polarization with `h_{xx} = -h_{yy}` and the `×`
polarization with `h_{xy} = h_{yx}`, each modulated by a profile `f(t - z)` of the wave phase. No
component carrying a `z` index is excited (transversality) and the `xx` and `yy` components cancel
(tracelessness), so the wave carries the two helicity states of a massless spin-`2` field. The
module packages the wave as a `PlaneWave` and records its components.

## ii. Key results

- `PlaneWave` : the two polarization amplitudes and the profile of a plane wave.
- `PlaneWave.perturbation` : the metric perturbation of the wave.
- `PlaneWave.phase` : the wave phase `f(t - z)` at a point.
- `PlaneWave.perturbation_hComp_xx`, `PlaneWave.perturbation_hComp_yy`,
  `PlaneWave.perturbation_hComp_xy`, `PlaneWave.perturbation_hComp_yx` : the excited components.
- `PlaneWave.perturbation_hComp_of_propagation` : transversality, no component along `z`.
- `PlaneWave.perturbation_hComp_add_trace` : tracelessness, `h_{xx} + h_{yy} = 0`.

## iii. Table of contents

- A. Plane gravitational waves
  - A.1. The wave, its profile and its perturbation
  - A.2. Components, transversality and tracelessness

## iv. References

* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 35.
  [ref: mtw_1973_gravitation]
* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

/-!

## A. Plane gravitational waves

A wave travelling along `z` with only the `xx`, `yy` (`+` polarization) and `xy` (`×`
polarization) components excited is transverse, since no component along `z` is turned on, and
traceless, since the `xx` and `yy` components cancel.

-/

/-- A plane gravitational wave travelling along the `+z` direction, described by the amplitudes of
its `+` and `×` polarizations and its profile along the direction of propagation. -/
structure PlaneWave where
  /-- Amplitude of the `+` polarization, `h_{xx} = h₊ f`. -/
  hPlus : ℝ
  /-- Amplitude of the `×` polarization, `h_{xy} = h_× f`. -/
  hCross : ℝ
  /-- Profile `f` of the wave along the direction of propagation. -/
  profile : ℝ → ℝ

namespace PlaneWave

/-!

### A.1. The wave, its profile and its perturbation

The phase `f(t - z)` is the only place the coordinates enter, so every excited component of the
perturbation is a polarization amplitude times the phase.

-/

/-- The wave phase `f(t - z)` at the point `x`, `t` being the time and `z` the propagation
coordinate of `x`. -/
def phase (W : PlaneWave) (x : SpaceTime 3) : ℝ :=
  W.profile (x (Sum.inl 0) - x (Sum.inr 2))

/-- The metric perturbation of a plane wave: `h_{xx} = -h_{yy} = h₊ f`, `h_{xy} = h_{yx} = h_× f`,
and every other component zero. -/
noncomputable def perturbation (W : PlaneWave) : MetricPerturbation 3 where
  h x := CoordinateMetric.covTensorOfComp (fun i j =>
    let w := W.phase x
    let a : Fin 1 ⊕ Fin 3 := Sum.inr 0
    let b : Fin 1 ⊕ Fin 3 := Sum.inr 1
    if i = a ∧ j = a then W.hPlus * w
    else if i = b ∧ j = b then -(W.hPlus * w)
    else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then W.hCross * w
    else 0)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    simp [and_comm, or_comm])

/-!

### A.2. Components, transversality and tracelessness

-/

/-- The `+` polarization component: `h_{xx} = h₊ f`. -/
lemma perturbation_hComp_xx (W : PlaneWave) (x : SpaceTime 3) :
    W.perturbation.hComp x (Sum.inr 0) (Sum.inr 0) = W.hPlus * W.phase x := by
  simp [perturbation, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr,
    phase]

/-- The `yy` component: `h_{yy} = -h₊ f`. -/
lemma perturbation_hComp_yy (W : PlaneWave) (x : SpaceTime 3) :
    W.perturbation.hComp x (Sum.inr 1) (Sum.inr 1) = -(W.hPlus * W.phase x) := by
  simp [perturbation, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr,
    phase]

/-- The `×` polarization component: `h_{xy} = h_× f`. -/
lemma perturbation_hComp_xy (W : PlaneWave) (x : SpaceTime 3) :
    W.perturbation.hComp x (Sum.inr 0) (Sum.inr 1) = W.hCross * W.phase x := by
  simp [perturbation, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr,
    phase]

/-- The `yx` component: `h_{yx} = h_× f`. -/
lemma perturbation_hComp_yx (W : PlaneWave) (x : SpaceTime 3) :
    W.perturbation.hComp x (Sum.inr 1) (Sum.inr 0) = W.hCross * W.phase x := by
  simp [perturbation, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr,
    phase]

/-- A plane wave is transverse: every component carrying the propagation direction vanishes. -/
lemma perturbation_hComp_of_propagation (W : PlaneWave) (x : SpaceTime 3)
    {i j : Fin 1 ⊕ Fin 3} (hi : i = Sum.inr 2 ∨ j = Sum.inr 2) :
    W.perturbation.hComp x i j = 0 := by
  rcases hi with rfl | rfl <;>
    simp [perturbation, MetricPerturbation.hComp, CoordinateMetric.covTensorOfComp_basis_repr]

/-- A plane wave is traceless in its transverse plane: `h_{xx} + h_{yy} = 0`. -/
lemma perturbation_hComp_add_trace (W : PlaneWave) (x : SpaceTime 3) :
    W.perturbation.hComp x (Sum.inr 0) (Sum.inr 0) +
      W.perturbation.hComp x (Sum.inr 1) (Sum.inr 1) = 0 := by
  rw [perturbation_hComp_xx, perturbation_hComp_yy]
  ring

end PlaneWave

end Metrics.Linearized

end GeneralRelativity
