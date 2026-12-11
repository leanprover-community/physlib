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

# Weak-field Newtonian perturbation

## i. Overview

A weak potential `Φ` enters the metric through the isotropic diagonal perturbation
`h_{μν} = -2 Φ δ_{μν}`, the static weak-field limit whose `00` component reproduces the Newtonian
potential of a slowly moving source. The module records the components of the perturbation: the
diagonal ones are `-2Φ` and the off-diagonal ones vanish.

## ii. Key results

- `newtonianPerturbation` : weak-field isotropic Newtonian metric perturbation.
- `newtonianPerturbation_hComp_self` : the diagonal components `h_{μμ} = -2Φ`.
- `newtonianPerturbation_hComp_of_ne` : the off-diagonal components vanish.

## iii. Table of contents

- A. Weak-field Newtonian perturbation

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Linearized

variable {d : ℕ}

/-!

## A. Weak-field Newtonian perturbation

A weak potential `Φ` enters the metric through the isotropic diagonal perturbation
`h_{μν} = -2 Φ δ_{μν}`, the static weak-field limit whose `00` component reproduces the Newtonian
potential of a slowly moving source.

-/

/-- Weak-field isotropic Newtonian metric perturbation `h_{μν} = -2 Φ δ_{μν}`. -/
noncomputable def newtonianPerturbation (Φ : SpaceTime d → ℝ) : MetricPerturbation d where
  h x := CoordinateMetric.covTensorOfComp (fun μ ν =>
    if μ = ν then -2 * Φ x else 0)
  symm x := CoordinateMetric.covTensorOfComp_symm _ (by
    intro μ ν
    by_cases h : μ = ν
    · simp [h]
    · have h' : ¬ ν = μ := by simpa [eq_comm] using h
      simp [h, h'])

/-- The diagonal components of the Newtonian perturbation are `h_{μμ} = -2Φ`. -/
lemma newtonianPerturbation_hComp_self (Φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (μ : Fin 1 ⊕ Fin d) :
    (newtonianPerturbation Φ).hComp x μ μ = -2 * Φ x := by
  simp [newtonianPerturbation, MetricPerturbation.hComp,
    CoordinateMetric.covTensorOfComp_basis_repr]

/-- The off-diagonal components of the Newtonian perturbation vanish. -/
lemma newtonianPerturbation_hComp_of_ne (Φ : SpaceTime d → ℝ) (x : SpaceTime d)
    {μ ν : Fin 1 ⊕ Fin d} (hμν : μ ≠ ν) :
    (newtonianPerturbation Φ).hComp x μ ν = 0 := by
  simp [newtonianPerturbation, MetricPerturbation.hComp,
    CoordinateMetric.covTensorOfComp_basis_repr, hμν]

end Metrics.Linearized

end GeneralRelativity