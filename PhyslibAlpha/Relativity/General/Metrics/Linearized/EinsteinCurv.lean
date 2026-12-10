/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.RicciCurv

/-!

# Linearized Einstein tensor

First-order linearized Einstein tensor for a `MetricPerturbation` around Minkowski spacetime.

## i. Overview

Forming the trace-reversed combination `G^{(1)}_{ij} = R^{(1)}_{ij} - ½ η_{ij} R^{(1)}` defines
the first-order Einstein tensor around Minkowski spacetime, supplying the gravitational field
operator for linearized gauge invariance, Lorenz-gauge wave equations, gravitational radiation, and
the Newtonian Poisson limit.

## ii. Key results

- `linearizedEinstein` : linearized Einstein tensor `G^{(1)}_{ij}`.
- `linearizedEinstein_def` : its components `R^{(1)}_{ij} - ½ η_{ij} R^{(1)}`.
- `sum_ginvComp_mul_linearizedEinstein` : the contraction `η^{ij} G^{(1)}_{ij}`, which is
  `(1 - (1 + d)/2) R^{(1)}`, and so `-R^{(1)}` in four dimensions.

## iii. Table of contents

- A. Linearized Einstein tensor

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
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-!

## A. Linearized Einstein tensor

The weak-field Einstein tensor is the trace-reversed linearized Ricci tensor on Minkowski
background.

-/

/-- Linearized Einstein tensor `G^{(1)}_{ij} = R^{(1)}_{ij} - ½ η_{ij} R^{(1)}`. -/
noncomputable def linearizedEinstein (P : MetricPerturbation d) (x : SpaceTime d)
    (i j : Fin 1 ⊕ Fin d) : ℝ :=
  linearizedRicci P x i j
    - (1 / 2) * (CoordinateMetric.minkowski d).gComp x i j * linearizedRicciScalar P x

/-- The components of the linearized Einstein tensor,
`G^{(1)}_{ij} = R^{(1)}_{ij} - ½ η_{ij} R^{(1)}`. -/
lemma linearizedEinstein_def (P : MetricPerturbation d) (x : SpaceTime d)
    (i j : Fin 1 ⊕ Fin d) :
    linearizedEinstein P x i j = linearizedRicci P x i j
      - (1 / 2) * (CoordinateMetric.minkowski d).gComp x i j * linearizedRicciScalar P x := rfl

/-- The inverse-metric contraction of the linearized Einstein components is `(1 - (1 + d)/2)`
times the linearized Ricci scalar: `∑ η^{ij} G^{(1)}_{ij} = (1 - (1 + d)/2) R^{(1)}`. -/
lemma sum_ginvComp_mul_linearizedEinstein (P : MetricPerturbation d) (x : SpaceTime d) :
    (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j * linearizedEinstein P x i j) =
      (1 - ((d : ℝ) + 1) / 2) * linearizedRicciScalar P x := by
  calc (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j * linearizedEinstein P x i j)
      = ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
          ((CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci P x i j
            - ((1 / 2) * linearizedRicciScalar P x) *
              ((CoordinateMetric.minkowski d).ginvComp x i j *
                (CoordinateMetric.minkowski d).gComp x i j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [linearizedEinstein_def]
        ring
    _ = (∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
            (CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci P x i j)
          - ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
            ((1 / 2) * linearizedRicciScalar P x) *
              ((CoordinateMetric.minkowski d).ginvComp x i j *
                (CoordinateMetric.minkowski d).gComp x i j) := by
        simp only [Finset.sum_sub_distrib]
    _ = linearizedRicciScalar P x
          - ((1 / 2) * linearizedRicciScalar P x) *
            ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
              (CoordinateMetric.minkowski d).ginvComp x i j *
                (CoordinateMetric.minkowski d).gComp x i j := by
        rw [← linearizedRicciScalar_def]
        simp only [Finset.mul_sum]
    _ = linearizedRicciScalar P x -
          ((1 / 2) * linearizedRicciScalar P x) * ((d : ℝ) + 1) := by
        rw [CoordinateMetric.sum_ginvComp_mul_gComp (CoordinateMetric.minkowski d) (by trivial)]
    _ = (1 - ((d : ℝ) + 1) / 2) * linearizedRicciScalar P x := by ring

end Metrics.Linearized

end GeneralRelativity