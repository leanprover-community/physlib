/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic

/-!

# Linearized metric perturbations

A first-order symmetric perturbation `h_{μν}` of the flat metric `η_{μν}` on a coordinate chart
`SpaceTime d`.

## i. Overview

In linearized general relativity the metric is expanded around Minkowski spacetime as
`g_{μν}(x) = η_{μν} + h_{μν}(x)` with `|h_{μν}| ≪ 1`, the background `η` being the flat coordinate
metric `CoordinateMetric.minkowski`. The perturbation is a genuine `(0, 2)` tensor field: it takes
values in `ℝT[d, .down, .down]`, so its two lower slots carry the same variance as the metric they
perturb, and contracting it with the inverse background raises them as for any covariant tensor. A
`MetricPerturbation` pairs such a field with the pointwise symmetry `h_{μν} = h_{νμ}` that a metric
perturbation must have.

Component access is through `MetricPerturbation.hComp`, which evaluates the field in the standard
basis of the tensor species, exactly as `CoordinateMetric.gComp` does for a metric.

## ii. Key results

- `MetricPerturbation` : a symmetric `(0, 2)` perturbation field `h_{μν}(x)` of the flat metric.
- `MetricPerturbation.hComp` : the standard-basis components `h_{μν}` of the perturbation.
- `MetricPerturbation.hComp_symm` : component symmetry `h_{μν}(x) = h_{νμ}(x)`.
- `MetricPerturbation.IsC2At` : `C²` regularity of every component at a chart point, and
  `MetricPerturbation.IsC2At.eventually` the same on a neighbourhood.
- `MetricPerturbation.add`, `MetricPerturbation.add_hComp` : pointwise sum of two
  perturbations, and its components.
- `MetricPerturbation.scale`, `MetricPerturbation.hComp_scale` : pointwise multiple of a
  perturbation, and its components.
- `MetricPerturbation.ext` : two perturbations with the same field at every chart point are equal.

## iii. Table of contents

- A. The perturbation field and its components
- B. Regularity and addition

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

namespace Metrics.Linearized

/-- A small symmetric `(0, 2)` perturbation `h_{μν}(x)` of the flat metric `η_{μν}` on a
coordinate chart. -/
structure MetricPerturbation (d : ℕ := 3) where
  /-- The covariant perturbation field `h_{μν}(x)`. -/
  h : SpaceTime d → ℝT[d, .down, .down]
  /-- Pointwise symmetry `h_{μν}(x) = h_{νμ}(x)`. -/
  symm : ∀ x, {h x | μ ν = h x | ν μ}ᵀ

namespace MetricPerturbation

variable {d : ℕ}

/-!

## A. The perturbation field and its components

The metric perturbation is the difference between the perturbed metric and the flat background, so
it is a rank-`(0, 2)` tensor on the chart rather than a matrix of numbers.

-/

/-- Standard-basis component `h_{μν}(x)` of a metric perturbation. -/
noncomputable def hComp (P : MetricPerturbation d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr (P.h x) ![μ, ν]

/-- A metric perturbation is symmetric in its two indices: `h_{μν} = h_{νμ}` at every chart
point. -/
lemma hComp_symm (P : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    P.hComp x μ ν = P.hComp x ν μ := by
  have h := congrArg (fun t : ℝT[d, .down, .down] => (Tensor.basis _).repr t ![μ, ν])
    (P.symm x)
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    IsReindexing.inv_eq_of_rightInverse ![1, 0] ![1, 0] (by decide) (by decide)] at h
  have hp : (fun i : Fin 2 => ![μ, ν] (![1, 0] i)) = ![ν, μ] := by
    ext i; fin_cases i <;> rfl
  simpa [hComp, hp] using h

/-!

## B. Regularity and addition

First-order curvature needs the components of `h` twice differentiable, and the linearized
equations are linear, so the perturbation fields carry a pointwise `C²` predicate and a pointwise
sum.

-/

/-- Every component of a metric perturbation is `C²` at the point `x`. -/
def IsC2At (P : MetricPerturbation d) (x : SpaceTime d) : Prop :=
  ∀ μ ν, ContDiffAt ℝ 2 (fun z => P.hComp z μ ν) x

/-- Pointwise `C²` regularity of a metric perturbation extends to an open neighbourhood. -/
lemma IsC2At.eventually {P : MetricPerturbation d} {x : SpaceTime d} (hP : P.IsC2At x) :
    ∀ᶠ y in nhds x, P.IsC2At y := by
  dsimp only [IsC2At]
  rw [Filter.eventually_all]; intro μ; rw [Filter.eventually_all]; intro ν
  exact (hP μ ν).eventually (by simp)

/-- Pointwise sum `(P + Q)_{μν}(x) = P_{μν}(x) + Q_{μν}(x)` of two metric perturbations. -/
def add (P Q : MetricPerturbation d) : MetricPerturbation d where
  h x := P.h x + Q.h x
  symm x := by
    have h := congrArg₂ (· + ·) (P.symm x) (Q.symm x)
    simpa only [map_add] using h

/-- The components of a pointwise sum are the sums of the components. -/
lemma add_hComp (P Q : MetricPerturbation d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (P.add Q).hComp x μ ν = P.hComp x μ ν + Q.hComp x μ ν := by
  simp [hComp, add]

/-- Pointwise multiple `(c h)_{μν}(x) = c h_{μν}(x)` of a metric perturbation, so that
perturbations of a fixed chart can be rescaled.
-/
noncomputable def scale (c : ℝ) (P : MetricPerturbation d) : MetricPerturbation d where
  h x := CoordinateMetric.covTensorOfComp (fun μ ν => c * P.hComp x μ ν)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    rw [P.hComp_symm x μ ν])

/-- The components of a pointwise multiple are the multiples of the components. -/
lemma hComp_scale (c : ℝ) (P : MetricPerturbation d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) :
    (MetricPerturbation.scale c P).hComp x μ ν = c * P.hComp x μ ν := by
  simp [MetricPerturbation.scale, hComp, CoordinateMetric.covTensorOfComp_basis_repr]

/-- Two perturbations are equal once their fields agree at every chart point. -/
@[ext]
lemma ext {P Q : MetricPerturbation d} (h : ∀ x, P.h x = Q.h x) : P = Q := by
  obtain ⟨hP, sP⟩ := P
  obtain ⟨hQ, sQ⟩ := Q
  simp only at h
  have hh : hP = hQ := funext h
  cases hh
  congr

end MetricPerturbation

end Metrics.Linearized

end GeneralRelativity
