/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.TeVeS.Aether
import Mathlib.Tactic.Ring

/-!

# The TeVeS aether stress-energy tensor

The aether kinetic stress-energy tensor in the flat frame.

## i. Overview

The aether kinetic stress-energy tensor in the flat `+---` frame is
`T^U_{μν} = ∑_ρ η^{ρρ} F_{μρ} F_{νρ} - ¼ η_{μν} F^{ρσ} F_{ρσ}`. It is symmetric and traceless
in four dimensions.

## ii. Key results

- `aetherStressEnergy`, `aetherStressEnergy_eq`, `aetherStressEnergyTensor`,
  `aetherStressEnergyTensor_basis_repr_apply` : the component and tensor aether stress-energy.
- `aetherStressEnergy_symm`, `aetherStressEnergyTensor_symm`, `aetherStressEnergy_trace` : its
  symmetry and vanishing trace.

## iii. Table of contents

- A. Aether stress-energy

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open Metrics.Conformal
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!
## A. Aether stress-energy

The kinetic stress-energy tensor comes from the aether field strength and is symmetric and
traceless in four dimensions.
-/

/-- The aether kinetic stress-energy tensor in the flat `+---` frame:
`T^U_{μν} = ∑_ρ η^{ρρ} F_{μρ} F_{νρ} - ¼ η_{μν} F^{ρσ} F_{ρσ}`. -/
noncomputable def aetherStressEnergy (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (∑ ρ : Fin 1 ⊕ Fin 3,
      minkowskiDiag ρ * aetherFieldStrength U x μ ρ * aetherFieldStrength U x ν ρ)
    - (1 / 4) * (if μ = ν then minkowskiDiag μ else 0) *
        aetherFieldStrengthSquared U x

/-- Evaluation of the aether stress-energy tensor components. -/
lemma aetherStressEnergy_eq (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherStressEnergy U x μ ν =
      (∑ ρ : Fin 1 ⊕ Fin 3,
          minkowskiDiag ρ * aetherFieldStrength U x μ ρ * aetherFieldStrength U x ν ρ)
        - (1 / 4) * (if μ = ν then minkowskiDiag μ else 0) *
            aetherFieldStrengthSquared U x := rfl

/-- The aether kinetic stress-energy tensor as a covariant `(0, 2)` real Lorentz tensor. -/
noncomputable def aetherStressEnergyTensor (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (aetherStressEnergy U x)

/-- Standard-basis components of `aetherStressEnergyTensor` are the aether stress-energy
components. -/
@[simp] lemma aetherStressEnergyTensor_basis_repr_apply
    (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (aetherStressEnergyTensor U x) b =
      aetherStressEnergy U x (b 0) (b 1) := by
  simp [aetherStressEnergyTensor]

/-- The aether stress-energy tensor is symmetric. -/
lemma aetherStressEnergy_symm (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherStressEnergy U x μ ν = aetherStressEnergy U x ν μ := by
  rw [aetherStressEnergy_eq, aetherStressEnergy_eq]
  have hsum :
      (∑ ρ : Fin 1 ⊕ Fin 3,
        minkowskiDiag ρ * aetherFieldStrength U x μ ρ * aetherFieldStrength U x ν ρ) =
      (∑ ρ : Fin 1 ⊕ Fin 3,
        minkowskiDiag ρ * aetherFieldStrength U x ν ρ * aetherFieldStrength U x μ ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [hsum]
  by_cases h : μ = ν
  · subst ν
    ring
  · simp only [h, Ne.symm h, ite_false]

/-- The aether stress-energy tensor is symmetric in its two indices. -/
lemma aetherStressEnergyTensor_symm (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) :
    {aetherStressEnergyTensor U x | μ ν = aetherStressEnergyTensor U x | ν μ}ᵀ :=
  CoordinateMetric.covTensorOfComp_symm _ (aetherStressEnergy_symm U x)

/-- The aether kinetic stress-energy tensor is traceless in four dimensions. -/
lemma aetherStressEnergy_trace (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * aetherStressEnergy U x μ μ) = 0 := by
  simp only [aetherStressEnergy, aetherFieldStrengthSquared, Fintype.sum_sum_type,
    Fin.sum_univ_one, Fin.sum_univ_three, minkowskiDiag, minkowskiMatrix.inl_0_inl_0,
    minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  ring

end TeVeS

end Modified

end GeneralRelativity
