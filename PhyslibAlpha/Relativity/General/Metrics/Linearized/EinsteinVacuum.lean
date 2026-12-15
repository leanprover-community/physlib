/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.Linearity

/-!

# The linearized vacuum field equations

Away from matter the first-order Einstein tensor vanishes, and weak-field solutions superpose.

## i. Overview

The exact Einstein tensor vanishes away from matter, so its first-order part vanishes as well:
this is the linearized vacuum Einstein equation, one equation at each chart point and for each pair
of indices. Because the first-order Einstein tensor is linear in the perturbation, weak-field
solutions superpose: the sum of two vacuum solutions is a vacuum solution, and so is a multiple of
one. That is what lets a gravitational wave be built from its two polarizations and the potential of
several sources be the sum of the individual potentials.

## ii. Key results

- `linearizedEinsteinVacuum` : the linearized vacuum field equations `G^{(1)}_{ij} = 0`.
- `linearizedEinsteinVacuum.add`, `linearizedEinsteinVacuum.scale` : the vacuum equations are solved
  by sums and multiples of solutions, that is, weak-field solutions superpose.

## iii. Table of contents

- A. The linearized vacuum field equations
- B. Superposition of vacuum solutions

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

## A. The linearized vacuum field equations

Away from matter the exact Einstein tensor vanishes, so its first-order part must vanish as well:
this is the linearized vacuum Einstein equation, one equation per pair of indices and chart point.

-/

/-- The linearized vacuum field equations: the first-order Einstein tensor vanishes at every chart
point and for every pair of indices. -/
def linearizedEinsteinVacuum (P : MetricPerturbation d) : Prop :=
  ∀ (x : SpaceTime d) (i j : Fin 1 ⊕ Fin d), linearizedEinstein P x i j = 0

/-!

## B. Superposition of vacuum solutions

Because the first-order Einstein tensor is additive and homogeneous in the perturbation, the set of
perturbations that solve the vacuum equations is closed under sums and multiples.

-/

/-- Superposition of vacuum solutions: the sum of two twice differentiable perturbations that each
solve the linearized vacuum equations solves them too. -/
lemma linearizedEinsteinVacuum.add {P Q : MetricPerturbation d}
    (hP : ∀ x, P.IsC2At x) (hQ : ∀ x, Q.IsC2At x)
    (hvP : linearizedEinsteinVacuum P) (hvQ : linearizedEinsteinVacuum Q) :
    linearizedEinsteinVacuum (P.add Q) := by
  intro x i j
  rw [linearizedEinstein_add (hP x) (hQ x) i j, hvP x i j, hvQ x i j, add_zero]

/-- Rescaling a vacuum solution gives another vacuum solution. -/
lemma linearizedEinsteinVacuum.scale (c : ℝ) {P : MetricPerturbation d}
    (hP : ∀ x, P.IsC2At x) (hv : linearizedEinsteinVacuum P) :
    linearizedEinsteinVacuum (MetricPerturbation.scale c P) := by
  intro x i j
  rw [linearizedEinstein_scale c (hP x) i j, hv x i j, mul_zero]

end Metrics.Linearized

end GeneralRelativity
