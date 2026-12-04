/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.Ricci.Scalar

/-!

# Ricci scalar of a coordinate metric

The scalar curvature of a spacetime coordinate metric field.

## i. Overview

Contracting the Ricci components of a metric with its inverse metric gives the scalar curvature
`R = g^{σν} Ric_{σν}`, the curvature invariant of the Einstein–Hilbert action. In coordinates the
trace is a sum over the inverse-metric components and the Ricci components of the same metric, so
it needs no derivatives beyond those already used for the Christoffel symbols. A metric that is
constant in a neighbourhood of a point has vanishing scalar curvature there. This file sits in the
`CoordinateMetric` hierarchy, alongside `CoordinateMetric/Ricci.lean`, and states the scalar both
through `ricciComp` and as the trace of the packaged `RicciTensor`.

## ii. Key results

- `CoordinateMetric.ricciScalar` : the Ricci scalar `R = ∑ σ ν, g^{σν} Ric_{σν}` of a coordinate
  metric.
- `CoordinateMetric.ricciScalar_eq_ricciScalarOfRiemann` : the scalar curvature of the packaged
  `RiemannTensor`, `ricciScalarOfRiemann g^{·} R`.
- `CoordinateMetric.ricciScalar_eq_sum_ginvComp_ricciTensor` : the scalar as the trace
  `∑ σ ν, g^{σν} (ricciTensor hdom hgC2).comp σ ν` of the packaged coordinate Ricci tensor.
- `CoordinateMetric.ricciScalar_eq_sum_ginvComp_ricciComp_swap` : the scalar is unchanged by
  swapping the two Ricci indices.
- `CoordinateMetric.ricciScalar_eq_diag` : reduction to `∑ σ, g^{σσ} Ric_{σσ}` for a diagonal
  inverse metric.
- `CoordinateMetric.ricciScalar_const` : vanishing Ricci scalar for a locally constant metric.

## iii. Table of contents

- A. The Ricci scalar of a metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. The Ricci scalar of a metric

The trace reuses both `ginvComp` and `ricciComp` of the same coordinate metric.

-/

/-- The Ricci scalar of a metric on `SpaceTime d`: `R = ∑ σ ν, g^{σν} Ric_{σν}`, the trace of the
Ricci tensor against the inverse metric. -/
noncomputable def ricciScalar {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) : ℝ :=
  ∑ σ, ∑ ν, C.ginvComp x σ ν * C.ricciComp x σ ν

/-- The Ricci scalar as the trace `∑ σ ν, g^{σν} Ric_{σν}` of the Ricci components against the
inverse metric. -/
lemma ricciScalar_def {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    C.ricciScalar x = ∑ σ, ∑ ν, C.ginvComp x σ ν * C.ricciComp x σ ν := rfl

/-- The Ricci scalar of a coordinate metric is the Ricci scalar of its curvature read as a
`RiemannTensor`, with the same inverse metric: `R = ricciScalarOfRiemann g^{·} R`. -/
lemma ricciScalar_eq_ricciScalarOfRiemann {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.ricciScalar x =
      ricciScalarOfRiemann (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) := by
  simp only [ricciScalar_def, ricciScalarOfRiemann_def]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [C.ricciComp_eq_ricciOfRiemannComp hdom hgC2]

/-- The Ricci scalar is the trace of the packaged coordinate Ricci tensor against the inverse
metric: `R = ∑ σ ν, g^{σν} (ricciTensor hdom hgC2).comp σ ν`. -/
lemma ricciScalar_eq_sum_ginvComp_ricciTensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.ricciScalar x =
      ∑ σ, ∑ ν, C.ginvComp x σ ν * (C.ricciTensor hdom hgC2).comp σ ν := by
  rw [C.ricciScalar_eq_ricciScalarOfRiemann hdom hgC2,
    ricciScalarOfRiemann_eq_sum_ginvComp_comp (C.ginvComp x)
      (C.ginvComp_symm (mem_of_mem_nhds hdom)) (C.toRiemannTensorOfC2 hdom hgC2)]
  simp only [← C.ricciTensor_def]

/-- The scalar curvature only sees the symmetric part of the Ricci tensor: swapping the two Ricci
indices leaves it unchanged, by `ricciComp_symm`. -/
lemma ricciScalar_eq_sum_ginvComp_ricciComp_swap {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.ricciScalar x = ∑ σ, ∑ ν, C.ginvComp x σ ν * C.ricciComp x ν σ := by
  simp only [ricciScalar_def]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [C.ricciComp_symm hdom hgC2]

/-- For a diagonal inverse metric the Ricci scalar reduces to the single sum
`∑ σ, g^{σσ} Ric_{σσ}`. -/
lemma ricciScalar_eq_diag {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hdiag : ∀ k l, k ≠ l → C.ginvComp x k l = 0) :
    C.ricciScalar x = ∑ σ, C.ginvComp x σ σ * C.ricciComp x σ σ := by
  simp only [ricciScalar_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · intro ν _ hνσ
    rw [hdiag σ ν hνσ.symm, zero_mul]
  · intro hσ
    exact absurd (Finset.mem_univ _) hσ

/-- If the metric is constant in a neighborhood of a spacetime point, its Ricci scalar vanishes
there. -/
lemma ricciScalar_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : C.ricciScalar x = 0 := by
  simp [ricciScalar_def, C.ricciComp_const x hg]

end CoordinateMetric

end GeneralRelativity
