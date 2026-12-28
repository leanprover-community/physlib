/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.Relativity.Modified.MOG.STVGField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Stress-energy tensors of the flat STVG field

The massive-vector, scalar and total stress-energy tensors of the flat STVG field.

## i. Overview

The massive-vector stress-energy tensor `T_{μν}` is a covariant `(0, 2)` real Lorentz tensor,
symmetric with trace `-μ² φ_μ φ^μ`. The scalar kinetic and potential terms of the STVG action carry
a canonical stress-energy tensor `T^φ_{μν}`, also a covariant `(0, 2)` real Lorentz tensor,
symmetric with trace `-(∂μ)² - 4 V(μ)`. Adding the two gives the total stress-energy tensor of the
flat STVG field.

## ii. Key results

- `STVGField.vectorStressEnergyTensor`, `STVGField.vectorStressEnergyTensor_symm`,
  `STVGField.vectorStressEnergy_trace` : the massive-vector stress-energy tensor, its symmetry
  and its trace.
- `STVGField.scalarStressEnergyTensor`, `STVGField.scalarStressEnergyTensor_symm`,
  `STVGField.scalarStressEnergy_trace` : the scalar stress-energy tensor, its symmetry and its
  trace.
- `STVGField.totalStressEnergyTensor`, `STVGField.totalStressEnergyTensor_symm`,
  `STVGField.totalStressEnergy_trace` : the total vector-plus-scalar stress-energy tensor, its
  symmetry and its trace.
- `STVGField.vectorStressEnergy`, `STVGField.scalarStressEnergy`,
  `STVGField.totalStressEnergy` : the standard-basis component forms of the tensors.

## iii. Table of contents

- A. The stress-energy tensors

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open SpaceTime
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-! ## A. The stress-energy tensors -/

/-- The massive-vector stress-energy tensor in lower indices in the flat `+---` STVG frame is
`T_{μν} = B_{μρ} B_ν^ρ - ¼ η_{μν} B_{ρσ} B^{ρσ}
+ μ² (φ_μ φ_ν - ½ η_{μν} φ_ρ φ^ρ)`. -/
noncomputable def STVGField.vectorStressEnergy (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (∑ ρ : Fin 1 ⊕ Fin 3, minkowskiDiag ρ * F.fieldStrength x μ ρ *
      F.fieldStrength x ν ρ)
    - (1 / 4) * (if μ = ν then minkowskiDiag μ else 0) * F.fieldStrengthSquared x
    + F.scalar x ^ 2 *
      (F.vector x μ * F.vector x ν
        - (1 / 2) * (if μ = ν then minkowskiDiag μ else 0) * F.phiSquared x)

/-- The massive-vector stress-energy tensor as a covariant `(0, 2)` real Lorentz tensor. -/
noncomputable def STVGField.vectorStressEnergyTensor (F : STVGField) (x : SpaceTime 3) :
    ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (F.vectorStressEnergy x)

/-- Standard-basis components of `STVGField.vectorStressEnergyTensor` are the vector
stress-energy components. -/
@[simp]
lemma STVGField.vectorStressEnergyTensor_basis_repr_apply (F : STVGField) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (F.vectorStressEnergyTensor x) b =
      F.vectorStressEnergy x (b 0) (b 1) := by
  simp [STVGField.vectorStressEnergyTensor]

/-- The massive-vector stress-energy tensor is symmetric, `T_{μν} = T_{νμ}`. -/
lemma STVGField.vectorStressEnergy_symm (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.vectorStressEnergy x μ ν = F.vectorStressEnergy x ν μ := by
  have hsum :
      (∑ ρ : Fin 1 ⊕ Fin 3, minkowskiDiag ρ * F.fieldStrength x μ ρ *
        F.fieldStrength x ν ρ) =
      (∑ ρ : Fin 1 ⊕ Fin 3, minkowskiDiag ρ * F.fieldStrength x ν ρ *
        F.fieldStrength x μ ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [STVGField.vectorStressEnergy, STVGField.vectorStressEnergy, hsum]
  by_cases h : μ = ν
  · subst ν
    ring
  · simp only [h, Ne.symm h, ite_false]
    ring

/-- The vector stress-energy tensor is symmetric in its two indices. -/
lemma STVGField.vectorStressEnergyTensor_symm (F : STVGField) (x : SpaceTime 3) :
    {F.vectorStressEnergyTensor x | μ ν = F.vectorStressEnergyTensor x | ν μ}ᵀ :=
  CoordinateMetric.covTensorOfComp_symm _ (F.vectorStressEnergy_symm x)

/-- The trace `η^{μν} T_{μν} = ∑ μ, η^{μμ} T_{μμ}` of the massive-vector stress-energy tensor is
`-μ² φ_μ φ^μ`, the trace of a massive Proca field on shell. -/
lemma STVGField.vectorStressEnergy_trace (F : STVGField) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.vectorStressEnergy x μ μ) =
      -F.scalar x ^ 2 * F.phiSquared x := by
  simp only [STVGField.vectorStressEnergy, STVGField.fieldStrengthSquared, STVGField.phiSquared,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, minkowskiDiag,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  ring

/-- The scalar-field stress-energy tensor in the flat `+---` STVG frame is
`T^φ_{μν} = ∂_μ μ ∂_ν μ - η_{μν} ((∂μ)² / 2 + V(μ))`. -/
noncomputable def STVGField.scalarStressEnergy (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  SpaceTime.deriv μ F.scalar x * SpaceTime.deriv ν F.scalar x
    - (if μ = ν then minkowskiDiag μ else 0) *
      (F.scalarGradientSquared x / 2 + V (F.scalar x))

/-- The scalar-field stress-energy tensor as a covariant `(0, 2)` real Lorentz tensor. -/
noncomputable def STVGField.scalarStressEnergyTensor (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (F.scalarStressEnergy V x)

/-- Standard-basis components of `STVGField.scalarStressEnergyTensor` are the scalar
stress-energy components. -/
@[simp]
lemma STVGField.scalarStressEnergyTensor_basis_repr_apply (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (F.scalarStressEnergyTensor V x) b =
      F.scalarStressEnergy V x (b 0) (b 1) := by
  simp [STVGField.scalarStressEnergyTensor]

/-- The scalar-field stress-energy tensor is symmetric, `T^φ_{μν} = T^φ_{νμ}`. -/
lemma STVGField.scalarStressEnergy_symm (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.scalarStressEnergy V x μ ν = F.scalarStressEnergy V x ν μ := by
  simp only [STVGField.scalarStressEnergy]
  have hif : (if μ = ν then minkowskiDiag μ else 0) =
      (if ν = μ then minkowskiDiag ν else 0) := by
    by_cases h : μ = ν
    · subst ν
      rfl
    · simp [h, Ne.symm h]
  rw [hif]
  ring

/-- The scalar stress-energy tensor is symmetric in its two indices. -/
lemma STVGField.scalarStressEnergyTensor_symm (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) :
    {F.scalarStressEnergyTensor V x | μ ν = F.scalarStressEnergyTensor V x | ν μ}ᵀ :=
  CoordinateMetric.covTensorOfComp_symm _ (F.scalarStressEnergy_symm V x)

/-- The trace of the scalar-field stress-energy tensor is
`η^{μν} T^φ_{μν} = -(∂μ)² - 4 V(μ)`. -/
lemma STVGField.scalarStressEnergy_trace (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.scalarStressEnergy V x μ μ) =
      -F.scalarGradientSquared x - 4 * V (F.scalar x) := by
  simp only [STVGField.scalarStressEnergy, STVGField.scalarGradientSquared,
    minkowskiScalarGradientSquared, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    minkowskiDiag, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  ring

/-- The total flat STVG stress-energy tensor is the massive-vector stress-energy plus the scalar
stress-energy with scalar potential `V`. -/
noncomputable def STVGField.totalStressEnergy (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  F.vectorStressEnergy x μ ν + F.scalarStressEnergy V x μ ν

/-- The total flat STVG stress-energy tensor as a covariant `(0, 2)` real Lorentz tensor. -/
noncomputable def STVGField.totalStressEnergyTensor (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (F.totalStressEnergy V x)

/-- Standard-basis components of `STVGField.totalStressEnergyTensor` are the total
stress-energy components. -/
@[simp]
lemma STVGField.totalStressEnergyTensor_basis_repr_apply (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (F.totalStressEnergyTensor V x) b =
      F.totalStressEnergy V x (b 0) (b 1) := by
  simp [STVGField.totalStressEnergyTensor]

/-- The total STVG stress-energy tensor is symmetric. -/
lemma STVGField.totalStressEnergy_symm (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    F.totalStressEnergy V x μ ν = F.totalStressEnergy V x ν μ := by
  simp only [STVGField.totalStressEnergy]
  rw [F.vectorStressEnergy_symm x μ ν, F.scalarStressEnergy_symm V x μ ν]

/-- The total STVG stress-energy tensor is symmetric in its two indices. -/
lemma STVGField.totalStressEnergyTensor_symm (V : ℝ → ℝ) (F : STVGField)
    (x : SpaceTime 3) :
    {F.totalStressEnergyTensor V x | μ ν = F.totalStressEnergyTensor V x | ν μ}ᵀ :=
  CoordinateMetric.covTensorOfComp_symm _ (F.totalStressEnergy_symm V x)

/-- The trace of the total STVG stress-energy tensor is
`-μ² φ_μ φ^μ - (∂μ)² - 4 V(μ)`. -/
lemma STVGField.totalStressEnergy_trace (V : ℝ → ℝ) (F : STVGField) (x : SpaceTime 3) :
    (∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * F.totalStressEnergy V x μ μ) =
      -F.scalar x ^ 2 * F.phiSquared x - F.scalarGradientSquared x - 4 * V (F.scalar x) := by
  simp only [STVGField.totalStressEnergy, mul_add, Finset.sum_add_distrib]
  rw [F.vectorStressEnergy_trace x, F.scalarStressEnergy_trace V x]
  ring

end MOG

end GeneralRelativity.Modified
