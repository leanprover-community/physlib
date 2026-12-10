/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.RiemannCurv

/-!

# Linearized Ricci curvature

First-order linearized Ricci tensor and scalar curvature for a `MetricPerturbation` around
Minkowski spacetime.

## i. Overview

Contracting the first and third indices of the linearized Riemann tensor yields the first-order
Ricci tensor `R^{(1)}_{ij}`, and taking its Minkowski trace yields the linearized Ricci scalar
`R^{(1)} = η^{ij} R^{(1)}_{ij}`.

## ii. Key results

- `linearizedRicci`, `linearizedRicciScalar` : linearized Ricci tensor and Ricci scalar.

## iii. Table of contents

- A. Linearized Ricci tensor and scalar curvature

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

## A. Linearized Ricci tensor and scalar curvature

These contractions assemble the weak-field Ricci curvature entering the linearized Einstein tensor.

-/

/-- Linearized Ricci tensor `R^{(1)}_{ij} = ∑_r R^{(1)r}_{i r j}`. -/
noncomputable def linearizedRicci (P : MetricPerturbation d) (x : SpaceTime d)
    (i j : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ r : Fin 1 ⊕ Fin d, linearizedRiemann P x r i r j

/-- Linearized Ricci scalar `R^{(1)} = η^{ij} R^{(1)}_{ij}`. -/
noncomputable def linearizedRicciScalar (P : MetricPerturbation d) (x : SpaceTime d) : ℝ :=
  ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
    (CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci P x i j

/-- The linearized Ricci scalar is the contraction of the linearized Ricci tensor with the flat
inverse metric, `R^{(1)} = η^{ij} R^{(1)}_{ij}`. -/
lemma linearizedRicciScalar_def (P : MetricPerturbation d) (x : SpaceTime d) :
    linearizedRicciScalar P x =
      ∑ i : Fin 1 ⊕ Fin d, ∑ j : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x i j * linearizedRicci P x i j := rfl

end Metrics.Linearized

end GeneralRelativity