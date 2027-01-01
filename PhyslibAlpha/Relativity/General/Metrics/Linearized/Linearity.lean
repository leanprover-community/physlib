/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv

/-!

# Linearity of the linearized curvature

The first-order Christoffel symbols, Riemann and Ricci tensors, Ricci scalar and Einstein tensor are
linear in the metric perturbation.

## i. Overview

The linearized curvature is built from the components of the perturbation by first derivatives,
sums weighted by the constant background metric and constant combinations of those sums, so all of
it is linear in the perturbation. This module records additivity and homogeneity from the
Christoffel symbols up to the Einstein tensor. What it is for is superposition: weak-field solutions
add, so the field equations of a sum of sources are the sum of the field equations of the individual
sources.

## ii. Key results

- `linearizedChristoffel_add`, `linearizedRiemann_add`, `linearizedRicci_add`,
  `linearizedRicciScalar_add`, `linearizedEinstein_add` : additivity in the perturbation.
- `linearizedChristoffel_scale`, `linearizedRiemann_scale`, `linearizedRicci_scale`,
  `linearizedRicciScalar_scale`, `linearizedEinstein_scale` : homogeneity in the perturbation.

## iii. Table of contents

- A. Additivity in the perturbation
- B. Homogeneity in the perturbation

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18 (Sec. 18.1).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-!

## A. Additivity in the perturbation

Additivity propagates from the perturbation through the derivatives and the contractions with the
constant background metric, so the field equations of a sum of perturbations are the sums of their
field equations.

-/

/-- The first-order Christoffel symbols are additive in the perturbation. -/
lemma linearizedChristoffel_add {P Q : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) (ρ μ ν : Fin 1 ⊕ Fin d) :
    linearizedChristoffel (P.add Q) x ρ μ ν =
      linearizedChristoffel P x ρ μ ν + linearizedChristoffel Q x ρ μ ν := by
  simp only [linearizedChristoffel, MetricPerturbation.add_hComp]
  have hterm : ∀ l : Fin 1 ⊕ Fin d,
      (CoordinateMetric.minkowski d).ginvComp x ρ l *
        (∂_ μ (fun z => P.hComp z ν l + Q.hComp z ν l) x
          + ∂_ ν (fun z => P.hComp z μ l + Q.hComp z μ l) x
          - ∂_ l (fun z => P.hComp z μ ν + Q.hComp z μ ν) x) =
      (CoordinateMetric.minkowski d).ginvComp x ρ l *
        (∂_ μ (fun z => P.hComp z ν l) x + ∂_ ν (fun z => P.hComp z μ l) x
          - ∂_ l (fun z => P.hComp z μ ν) x)
        + (CoordinateMetric.minkowski d).ginvComp x ρ l *
          (∂_ μ (fun z => Q.hComp z ν l) x + ∂_ ν (fun z => Q.hComp z μ l) x
            - ∂_ l (fun z => Q.hComp z μ ν) x) := by
    intro l
    rw [SpaceTime.deriv_add_apply μ ((hP ν l).differentiableAt (by norm_num))
          ((hQ ν l).differentiableAt (by norm_num)),
      SpaceTime.deriv_add_apply ν ((hP μ l).differentiableAt (by norm_num))
          ((hQ μ l).differentiableAt (by norm_num)),
      SpaceTime.deriv_add_apply l ((hP μ ν).differentiableAt (by norm_num))
          ((hQ μ ν).differentiableAt (by norm_num))]
    ring
  simp only [hterm, Finset.sum_add_distrib]
  ring

/-- The first-order Riemann curvature is additive in the perturbation. -/
lemma linearizedRiemann_add {P Q : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    linearizedRiemann (P.add Q) x ρ σ μ ν =
      linearizedRiemann P x ρ σ μ ν + linearizedRiemann Q x ρ σ μ ν := by
  have hnear : ∀ᶠ y in nhds x, P.IsC2At y ∧ Q.IsC2At y :=
    hP.eventually.and hQ.eventually
  have hΓν : (fun y => linearizedChristoffel (P.add Q) y ρ ν σ) =ᶠ[nhds x]
      fun y => linearizedChristoffel P y ρ ν σ + linearizedChristoffel Q y ρ ν σ := by
    filter_upwards [hnear] with y hy
    exact linearizedChristoffel_add hy.1 hy.2 ρ ν σ
  have hΓμ : (fun y => linearizedChristoffel (P.add Q) y ρ μ σ) =ᶠ[nhds x]
      fun y => linearizedChristoffel P y ρ μ σ + linearizedChristoffel Q y ρ μ σ := by
    filter_upwards [hnear] with y hy
    exact linearizedChristoffel_add hy.1 hy.2 ρ μ σ
  rw [linearizedRiemann, linearizedRiemann, linearizedRiemann,
    SpaceTime.deriv_eq_of_eventuallyEq μ hΓν, SpaceTime.deriv_eq_of_eventuallyEq ν hΓμ,
    SpaceTime.deriv_add_apply μ (differentiableAt_linearizedChristoffel hP ρ ν σ)
      (differentiableAt_linearizedChristoffel hQ ρ ν σ),
    SpaceTime.deriv_add_apply ν (differentiableAt_linearizedChristoffel hP ρ μ σ)
      (differentiableAt_linearizedChristoffel hQ ρ μ σ)]
  ring

/-- The first-order Ricci tensor is additive in the perturbation. -/
lemma linearizedRicci_add {P Q : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) (i j : Fin 1 ⊕ Fin d) :
    linearizedRicci (P.add Q) x i j = linearizedRicci P x i j + linearizedRicci Q x i j := by
  simp only [linearizedRicci, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => linearizedRiemann_add hP hQ r i r j

/-- The first-order Ricci scalar is additive in the perturbation. -/
lemma linearizedRicciScalar_add {P Q : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) :
    linearizedRicciScalar (P.add Q) x =
      linearizedRicciScalar P x + linearizedRicciScalar Q x := by
  have hsplit : ∀ i : Fin 1 ⊕ Fin d,
      (∑ j : Fin 1 ⊕ Fin d,
          (CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci (P.add Q) x i j) =
        (∑ j : Fin 1 ⊕ Fin d,
          (CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci P x i j)
          + ∑ j : Fin 1 ⊕ Fin d,
            (CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci Q x i j := by
    intro i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [linearizedRicci_add hP hQ i j]
      ring
  simp only [linearizedRicciScalar, hsplit, Finset.sum_add_distrib]

/-- The first-order Einstein tensor is additive in the perturbation, so the linearized field
equations are linear. -/
lemma linearizedEinstein_add {P Q : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) (i j : Fin 1 ⊕ Fin d) :
    linearizedEinstein (P.add Q) x i j =
      linearizedEinstein P x i j + linearizedEinstein Q x i j := by
  rw [linearizedEinstein, linearizedEinstein, linearizedEinstein,
    linearizedRicci_add hP hQ i j, linearizedRicciScalar_add hP hQ]
  ring

/-!

## B. Homogeneity in the perturbation

The same operations are homogeneous, so a multiple of a perturbation has the multiple of its
curvature.

-/

/-- The first-order Christoffel symbols are homogeneous in the perturbation. -/
lemma linearizedChristoffel_scale (c : ℝ) {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (ρ μ ν : Fin 1 ⊕ Fin d) :
    linearizedChristoffel (MetricPerturbation.scale c P) x ρ μ ν =
      c * linearizedChristoffel P x ρ μ ν := by
  have hpt : ∀ l : Fin 1 ⊕ Fin d,
      (CoordinateMetric.minkowski d).ginvComp x ρ l *
        (∂_ μ (fun z => c * P.hComp z ν l) x + ∂_ ν (fun z => c * P.hComp z μ l) x
          - ∂_ l (fun z => c * P.hComp z μ ν) x) =
      c * ((CoordinateMetric.minkowski d).ginvComp x ρ l *
        (∂_ μ (fun z => P.hComp z ν l) x + ∂_ ν (fun z => P.hComp z μ l) x
          - ∂_ l (fun z => P.hComp z μ ν) x)) := by
    intro l
    rw [SpaceTime.deriv_const_mul_apply μ c ((hP ν l).differentiableAt (by norm_num)),
      SpaceTime.deriv_const_mul_apply ν c ((hP μ l).differentiableAt (by norm_num)),
      SpaceTime.deriv_const_mul_apply l c ((hP μ ν).differentiableAt (by norm_num))]
    ring
  simp only [linearizedChristoffel, MetricPerturbation.hComp_scale]
  rw [Finset.sum_congr rfl fun l _ => hpt l, ← Finset.mul_sum]
  ring

/-- The first-order Riemann curvature is homogeneous in the perturbation. -/
lemma linearizedRiemann_scale (c : ℝ) {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    linearizedRiemann (MetricPerturbation.scale c P) x ρ σ μ ν =
      c * linearizedRiemann P x ρ σ μ ν := by
  have hΓν : (fun y => linearizedChristoffel (MetricPerturbation.scale c P) y ρ ν σ)
      =ᶠ[nhds x] fun y => c * linearizedChristoffel P y ρ ν σ := by
    filter_upwards [hP.eventually] with y hy
    exact linearizedChristoffel_scale c hy ρ ν σ
  have hΓμ : (fun y => linearizedChristoffel (MetricPerturbation.scale c P) y ρ μ σ)
      =ᶠ[nhds x] fun y => c * linearizedChristoffel P y ρ μ σ := by
    filter_upwards [hP.eventually] with y hy
    exact linearizedChristoffel_scale c hy ρ μ σ
  rw [linearizedRiemann, linearizedRiemann, SpaceTime.deriv_eq_of_eventuallyEq μ hΓν,
    SpaceTime.deriv_eq_of_eventuallyEq ν hΓμ,
    SpaceTime.deriv_const_mul_apply μ c (differentiableAt_linearizedChristoffel hP ρ ν σ),
    SpaceTime.deriv_const_mul_apply ν c (differentiableAt_linearizedChristoffel hP ρ μ σ)]
  ring

/-- The first-order Ricci tensor is homogeneous in the perturbation. -/
lemma linearizedRicci_scale (c : ℝ) {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (i j : Fin 1 ⊕ Fin d) :
    linearizedRicci (MetricPerturbation.scale c P) x i j = c * linearizedRicci P x i j := by
  simp only [linearizedRicci, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => linearizedRiemann_scale c hP r i r j

/-- The first-order Ricci scalar is homogeneous in the perturbation. -/
lemma linearizedRicciScalar_scale (c : ℝ) {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) :
    linearizedRicciScalar (MetricPerturbation.scale c P) x =
      c * linearizedRicciScalar P x := by
  simp only [linearizedRicciScalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linearizedRicci_scale c hP i j]
  ring

/-- The first-order Einstein tensor is homogeneous in the perturbation. -/
lemma linearizedEinstein_scale (c : ℝ) {P : MetricPerturbation d} {x : SpaceTime d}
    (hP : P.IsC2At x) (i j : Fin 1 ⊕ Fin d) :
    linearizedEinstein (MetricPerturbation.scale c P) x i j =
      c * linearizedEinstein P x i j := by
  rw [linearizedEinstein, linearizedEinstein, linearizedRicci_scale c hP i j,
    linearizedRicciScalar_scale c hP]
  ring

end Metrics.Linearized

end GeneralRelativity
