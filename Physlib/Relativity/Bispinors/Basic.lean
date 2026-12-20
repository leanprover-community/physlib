/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.Bispinors.Pauli.ToTensor
/-!
# Bispinors

The Pauli matrices convert a Lorentz vector or covector to a bispinor.

## i. Overview

Each bispinor carries one left-handed and one right-handed Weyl index. Raising and lowering
these indices allows contractions with other spinor tensors while preserving the encoded
Lorentz vector or covector.

## ii. Key results

- `raise_lower_weyl_indices` recovers a bispinor after lowering and raising both indices.
- `contrBispinorUp_eq_metric_contr_contrBispinorDown` recovers the upper Weyl indices for a vector.
- `coBispinorUp_eq_metric_contr_coBispinorDown` gives the corresponding formula for a covector.

## iii. Table of contents

- A. Bispinors from Lorentz vectors and covectors
- B. Raising the Weyl indices

## iv. References

* None.
-/

@[expose] public section

open Matrix
open MatrixGroups
open Complex
open TensorProduct
open Fermion
noncomputable section
namespace complexLorentzTensor
open Lorentz
open PauliMatrix
/-!

## A. Bispinors from Lorentz vectors and covectors

-/
open TensorSpecies
open Tensor

TODO "Refactor bispinors to define e.g.
  `bispinorEquiv : ComplexVector ≃ₗ[ℂ] LeftHandedWeyl ⊗[ℂ] RightHandedWeyl`."

/-- A bispinor `pᵃᵃ` created from a lorentz vector `p^μ`. -/
def contrBispinorUp (p : ℂT[.up]) : ℂT[.upL, .upR] := permT id (IsReindexing.auto)
  {pauliCo | μ α β ⊗ p | μ}ᵀ

/-- A bispinor `pₐₐ` created from a lorentz vector `p^μ`. -/
def contrBispinorDown (p : ℂT[.up]) : ℂT[.downL, .downR] := permT id (IsReindexing.auto)
  {εL' | α α' ⊗ εR' | β β' ⊗ contrBispinorUp p | α β}ᵀ

/-- A bispinor `pᵃᵃ` created from a lorentz vector `p_μ`. -/
def coBispinorUp (p : ℂT[.down]) : ℂT[.upL, .upR] := permT id (IsReindexing.auto)
  {σ^^^ | μ α β ⊗ p | μ}ᵀ

/-- A bispinor `pₐₐ` created from a lorentz vector `p_μ`. -/
def coBispinorDown (p : ℂT[.down]) : ℂT[.downL, .downR] := permT id (IsReindexing.auto)
  {εL' | α α' ⊗ εR' | β β' ⊗ coBispinorUp p | α β}ᵀ

/-!

## B. Raising the Weyl indices

Lowering contracts the first slot of each lower-index Weyl metric and raising the second slot
of each upper-index metric. Antisymmetry gives two minus signs that cancel.

-/

set_option maxHeartbeats 800000 in
/-- Lowering and raising both indices recovers any tensor with one left-handed and one
right-handed Weyl index. -/
lemma raise_lower_weyl_indices (t : ℂT[.upL, .upR]) :
    let lowered : ℂT[.downL, .downR] := permT id IsReindexing.auto
      {εL' | α α' ⊗ εR' | β β' ⊗ t | α β}ᵀ
    {t | α β = εL | α α' ⊗ εR | β β' ⊗ lowered | α' β'}ᵀ := by
  dsimp only
  induction t using Tensor.induction_on_basis with
  | h b =>
    rw [basis_eq_ofGaussianInt, leftMetric_eq_ofGaussianInt, rightMetric_eq_ofGaussianInt,
      dualLeftMetric_eq_ofGaussianInt, dualRightMetric_eq_ofGaussianInt]
    simp only [prodT_ofGaussianInt_ofGaussianInt, contrT_ofGaussianInt, permT_ofGaussianInt]
    apply (Tensor.basis _).repr.injective
    ext a
    simp only [ofGaussianInt_basis_repr_apply]
    apply (Function.Injective.eq_iff GaussianInt.toComplex_injective).mpr
    revert b a
    decide +kernel
  | hzero => simp only [map_zero]
  | hsmul r t ht => simpa only [map_smul] using congrArg (r • ·) ht
  | hadd t u ht hu => simpa only [map_add] using congrArg₂ (· + ·) ht hu

/-- Raising both Weyl indices of the bispinor associated with a Lorentz vector recovers
its upper-index form. -/
lemma contrBispinorUp_eq_metric_contr_contrBispinorDown (p : ℂT[.up]) :
    {contrBispinorUp p | α β = εL | α α' ⊗ εR | β β' ⊗ contrBispinorDown p | α' β'}ᵀ :=
  raise_lower_weyl_indices (contrBispinorUp p)

/-- Raising both Weyl indices of the bispinor associated with a Lorentz covector recovers
its upper-index form. -/
lemma coBispinorUp_eq_metric_contr_coBispinorDown (p : ℂT[.down]) :
    {coBispinorUp p | α β = εL | α α' ⊗ εR | β β' ⊗ coBispinorDown p | α' β'}ᵀ :=
  raise_lower_weyl_indices (coBispinorUp p)

end complexLorentzTensor
end
