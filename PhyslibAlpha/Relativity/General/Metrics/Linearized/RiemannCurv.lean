/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.Christoffel
import Mathlib.Tactic.Ring

/-!

# Linearized Riemann curvature

The first-order Riemann curvature of the metric `η_{μν} + h_{μν}`.

## i. Overview

The coordinate Riemann tensor is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μl} Γ^l_{νσ} - Γ^ρ_{νl} Γ^l_{μσ}`. Expanding
`Γ = Γ^{(1)} + O(h²)` and keeping first order, the quadratic connection products drop and the whole
curvature sits in the derivatives of the first-order connection:

`R^{(1)ρ}_{σμν} = ∂_μ Γ^{(1)ρ}_{νσ} - ∂_ν Γ^{(1)ρ}_{μσ}`.

This module defines that first-order curvature from `linearizedChristoffel` and proves its
antisymmetry in the last two indices, the symmetry that survives linearization.

## ii. Key results

- `linearizedRiemann` : the first-order curvature `R^{(1)ρ}_{σμν}`.
- `linearizedRiemann_antisymm` : antisymmetry `R^{(1)ρ}_{σμν} = -R^{(1)ρ}_{σνμ}` in the last pair.

## iii. Table of contents

- A. The linearized curvature
- B. Antisymmetry in the last two indices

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

## A. The linearized curvature

To first order the connection products are quadratic in `h` and vanish, so the curvature is the
alternating sum of the derivatives of the first-order connection.

-/

/-- The first-order Riemann curvature
`R^{(1)ρ}_{σμν} = ∂_μ Γ^{(1)ρ}_{νσ} - ∂_ν Γ^{(1)ρ}_{μσ}` of the metric `η_{μν} + h_{μν}`. -/
noncomputable def linearizedRiemann (P : MetricPerturbation d) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ μ (fun y => linearizedChristoffel P y ρ ν σ) x
    - ∂_ ν (fun y => linearizedChristoffel P y ρ μ σ) x

/-!

## B. Antisymmetry in the last two indices

Antisymmetry is the one Riemann symmetry that is visible in the linearized expression itself, since
it holds for `∂_μ Γ_{νσ} - ∂_ν Γ_{μσ}` for any connection.

-/

/-- Antisymmetry of the linearized Riemann curvature in its last two indices. -/
lemma linearizedRiemann_antisymm (P : MetricPerturbation d) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    linearizedRiemann P x ρ σ μ ν = -linearizedRiemann P x ρ σ ν μ := by
  simp only [linearizedRiemann]
  ring

end Metrics.Linearized

end GeneralRelativity
