/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.Bispinors.Pauli.ToTensor
public import Physlib.Relativity.Fermions.Weyl.Duals
/-!
# Bispinors

The Pauli matrices convert complex Lorentz vectors and covectors into bispinors.

## i. Overview

Here a bispinor has one left-handed and one right-handed Weyl index. Raising and lowering
both indices commutes with the action of `SL(2,ℂ)` and allows contractions with other
spinor tensors.

## ii. Key results

- `Bispinor.indicesEquiv` relates upper- and lower-index bispinor representations.
- `Bispinor.indicesEquiv_apply` and `Bispinor.indicesEquiv_symm_apply` give the metric contractions.
- `raise_lower_weyl_indices` recovers a bispinor after lowering and raising both indices.
- `contrBispinorUp_eq_metric_contr_contrBispinorDown` recovers the upper Weyl indices for a vector.
- `coBispinorUp_eq_metric_contr_coBispinorDown` gives the corresponding formula for a covector.

## iii. Table of contents

- A. Bispinors from Lorentz vectors and covectors
- B. Raising and lowering the Weyl indices
  - B.1. The index equivalence
  - B.2. Metric contraction formulas
  - B.3. Recovering upper-index bispinors

## iv. References

* None.
-/

@[expose] public section

open Module Matrix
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

/-- The upper-index bispinor associated with a complex Lorentz vector. -/
def contrBispinorUp (p : ℂT[.up]) : ℂT[.upL, .upR] := permT id (IsReindexing.auto)
  {pauliCo | μ α β ⊗ p | μ}ᵀ

/-- The lower-index bispinor associated with a complex Lorentz vector. -/
def contrBispinorDown (p : ℂT[.up]) : ℂT[.downL, .downR] := permT id (IsReindexing.auto)
  {εL' | α α' ⊗ εR' | β β' ⊗ contrBispinorUp p | α β}ᵀ

/-- The upper-index bispinor associated with a complex Lorentz covector. -/
def coBispinorUp (p : ℂT[.down]) : ℂT[.upL, .upR] := permT id (IsReindexing.auto)
  {σ^^^ | μ α β ⊗ p | μ}ᵀ

/-- The lower-index bispinor associated with a complex Lorentz covector. -/
def coBispinorDown (p : ℂT[.down]) : ℂT[.downL, .downR] := permT id (IsReindexing.auto)
  {εL' | α α' ⊗ εR' | β β' ⊗ coBispinorUp p | α β}ᵀ

end complexLorentzTensor

namespace Bispinor

open complexLorentzTensor TensorSpecies Tensor

/-!

## B. Raising and lowering the Weyl indices

### B.1. The index equivalence

-/

/-- The equivariant equivalence lowering both Weyl indices of a bispinor under the
action of `SL(2,ℂ)`. -/
def indicesEquiv :
    (Representation.tprod LeftHandedWeyl.rep RightHandedWeyl.rep).Equiv
      (Representation.tprod DualLeftHandedWeyl.rep DualRightHandedWeyl.rep) :=
  Representation.Equiv.mk
    (TensorProduct.congr LeftHandedWeyl.dualEquiv.toLinearEquiv
      RightHandedWeyl.dualEquiv.toLinearEquiv)
    (LeftHandedWeyl.dualEquiv.toIntertwiningMap.tensor
      RightHandedWeyl.dualEquiv.toIntertwiningMap).isIntertwining'

/-- Lowering both indices of a product of Weyl spinors applies the duality map to each spinor. -/
lemma indicesEquiv_tmul (x : LeftHandedWeyl) (y : RightHandedWeyl) :
    indicesEquiv (x ⊗ₜ[ℂ] y) =
      LeftHandedWeyl.dualEquiv x ⊗ₜ[ℂ] RightHandedWeyl.dualEquiv y :=
  TensorProduct.congr_tmul _ _ _ _

/-- Raising both indices of a product of dual Weyl spinors applies the inverse duality maps. -/
lemma indicesEquiv_symm_tmul (x : DualLeftHandedWeyl) (y : DualRightHandedWeyl) :
    indicesEquiv.symm (x ⊗ₜ[ℂ] y) =
      LeftHandedWeyl.dualEquiv.symm x ⊗ₜ[ℂ] RightHandedWeyl.dualEquiv.symm y :=
  TensorProduct.congr_symm_tmul _ _ _ _

/-!

### B.2. Metric contraction formulas

The Weyl metrics are antisymmetric. Contracting the first slot of each lower-index metric
introduces a minus sign relative to the individual Weyl duality maps. The two signs cancel
when lowering both indices.

-/

private lemma indicesEquiv_basis (i j : Fin 2) :
    {fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR)
        (indicesEquiv (LeftHandedWeyl.basis i ⊗ₜ[ℂ] RightHandedWeyl.basis j)) | α' β' =
      εL' | α α' ⊗ εR' | β β' ⊗
      (fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR)
        (LeftHandedWeyl.basis i ⊗ₜ[ℂ] RightHandedWeyl.basis j)) | α β}ᵀ := by
  rw [indicesEquiv_tmul, fromPairT_apply_basis_repr, basis_eq_ofGaussianInt,
    dualLeftMetric_eq_ofGaussianInt, dualRightMetric_eq_ofGaussianInt]
  simp only [prodT_ofGaussianInt_ofGaussianInt, contrT_ofGaussianInt, permT_ofGaussianInt]
  apply (Tensor.basis _).repr.injective
  ext a
  refine (fromPairT_basis_repr (S := complexLorentzTensor) (c := .downL) (c1 := .downR)
    _ a).trans ?_
  refine (Basis.tensorProduct_repr_tmul_apply DualLeftHandedWeyl.basis DualRightHandedWeyl.basis
    _ _ (a 0) (a 1)).trans ?_
  have hL (i k : Fin 2) :
      DualLeftHandedWeyl.basis.repr (LeftHandedWeyl.dualEquiv (LeftHandedWeyl.basis i)) k =
        GaussianInt.toComplex
          (if k = 0 ∧ i = 1 then 1 else if k = 1 ∧ i = 0 then -1 else 0) := by
    rw [LeftHandedWeyl.dualEquiv_hom_hom_apply, LeftHandedWeyl.toFin2ℂ_eq_val,
      LeftHandedWeyl.basis_val, Matrix.mulVec_single_one, DualLeftHandedWeyl.basis,
      Basis.ofEquivFun_repr_apply]
    exact show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) k i = _ from by
      fin_cases i <;> fin_cases k <;> norm_num [GaussianInt.toComplex]
  have hR (i k : Fin 2) :
      DualRightHandedWeyl.basis.repr (RightHandedWeyl.dualEquiv (RightHandedWeyl.basis i)) k =
        GaussianInt.toComplex
          (if k = 0 ∧ i = 1 then 1 else if k = 1 ∧ i = 0 then -1 else 0) := by
    rw [RightHandedWeyl.dualEquiv_hom_hom_apply, RightHandedWeyl.toFin2ℂ_eq_val,
      RightHandedWeyl.basis_val, Matrix.mulVec_single_one, DualRightHandedWeyl.basis,
      Basis.ofEquivFun_repr_apply]
    exact show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) k i = _ from by
      fin_cases i <;> fin_cases k <;> norm_num [GaussianInt.toComplex]
  refine (congrArg₂ (· * ·) (hR j (a 1)) (hL i (a 0))).trans ?_
  refine (map_mul GaussianInt.toComplex _ _).symm.trans ?_
  refine (congrArg GaussianInt.toComplex ?_).trans (ofGaussianInt_basis_repr_apply _ a).symm
  clear hL hR
  revert i j a
  decide +kernel

/-- Lowering both Weyl indices corresponds to contracting the lower-index Weyl metrics. -/
lemma indicesEquiv_apply (x : LeftHandedWeyl ⊗[ℂ] RightHandedWeyl) :
    indicesEquiv x =
      dualLeftDualRightToMatrix.symm
        (toMatrix (permT id IsReindexing.auto
          {εL' | α α' ⊗ εR' | β β' ⊗
            (fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR) x) | α β}ᵀ :
              ℂT[.downL, .downR])) := by
  have h : fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR)
      (indicesEquiv x) =
      permT id IsReindexing.auto
        {εL' | α α' ⊗ εR' | β β' ⊗
          (fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR) x) | α β}ᵀ := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (Basis.mem_span (Basis.tensorProduct LeftHandedWeyl.basis RightHandedWeyl.basis) x)
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [Basis.tensorProduct_apply]
      refine (indicesEquiv_basis i j).trans ?_
      apply permT_congr
      · funext k
        fin_cases k <;> rfl
      · rfl
    · simp only [map_zero]
    · intro t u _ _ ht hu
      simpa only [map_add] using congrArg₂ (· + ·) ht hu
    · intro r t _ ht
      simpa only [map_smul] using congrArg (r • ·) ht
  rw [← h]
  obtain ⟨M, hM⟩ := dualLeftDualRightToMatrix.symm.surjective (indicesEquiv x)
  rw [← hM, show fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR)
    (dualLeftDualRightToMatrix.symm M) =
      fromMatrixT (S := complexLorentzTensor) .downL .downR M from rfl,
    toMatrix_fromMatrixT]

private lemma indicesEquiv_symm_basis (i j : Fin 2) :
    {fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR)
        (indicesEquiv.symm
          (DualLeftHandedWeyl.basis i ⊗ₜ[ℂ] DualRightHandedWeyl.basis j)) | α β =
      εL | α α' ⊗ εR | β β' ⊗
      (fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR)
        (DualLeftHandedWeyl.basis i ⊗ₜ[ℂ] DualRightHandedWeyl.basis j)) | α' β'}ᵀ := by
  rw [indicesEquiv_symm_tmul, fromPairT_apply_basis_repr, basis_eq_ofGaussianInt,
    leftMetric_eq_ofGaussianInt, rightMetric_eq_ofGaussianInt]
  simp only [prodT_ofGaussianInt_ofGaussianInt, contrT_ofGaussianInt, permT_ofGaussianInt]
  apply (Tensor.basis _).repr.injective
  ext a
  refine (fromPairT_basis_repr (S := complexLorentzTensor) (c := .upL) (c1 := .upR)
    _ a).trans ?_
  refine (Basis.tensorProduct_repr_tmul_apply LeftHandedWeyl.basis RightHandedWeyl.basis
    _ _ (a 0) (a 1)).trans ?_
  have hL (i k : Fin 2) :
      LeftHandedWeyl.basis.repr (LeftHandedWeyl.dualEquiv.symm (DualLeftHandedWeyl.basis i)) k =
        GaussianInt.toComplex
          (if k = 0 ∧ i = 1 then -1 else if k = 1 ∧ i = 0 then 1 else 0) := by
    rw [LeftHandedWeyl.dualEquiv_inv_hom_apply, DualLeftHandedWeyl.toFin2ℂ_eq_val,
      DualLeftHandedWeyl.basis_val, Matrix.mulVec_single_one, LeftHandedWeyl.basis,
      Basis.ofEquivFun_repr_apply]
    exact show (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) k i = _ from by
      fin_cases i <;> fin_cases k <;> norm_num [GaussianInt.toComplex]
  have hR (i k : Fin 2) :
      RightHandedWeyl.basis.repr (RightHandedWeyl.dualEquiv.symm (DualRightHandedWeyl.basis i)) k =
        GaussianInt.toComplex
          (if k = 0 ∧ i = 1 then -1 else if k = 1 ∧ i = 0 then 1 else 0) := by
    rw [RightHandedWeyl.dualEquiv_inv_hom_apply, DualRightHandedWeyl.toFin2ℂ_eq_val,
      DualRightHandedWeyl.basis_val, Matrix.mulVec_single_one, RightHandedWeyl.basis,
      Basis.ofEquivFun_repr_apply]
    exact show (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) k i = _ from by
      fin_cases i <;> fin_cases k <;> norm_num [GaussianInt.toComplex]
  refine (congrArg₂ (· * ·) (hR j (a 1)) (hL i (a 0))).trans ?_
  refine (map_mul GaussianInt.toComplex _ _).symm.trans ?_
  refine (congrArg GaussianInt.toComplex ?_).trans (ofGaussianInt_basis_repr_apply _ a).symm
  clear hL hR
  revert i j a
  decide +kernel

/-- Raising both Weyl indices corresponds to contracting the upper-index Weyl metrics. -/
lemma indicesEquiv_symm_apply (x : DualLeftHandedWeyl ⊗[ℂ] DualRightHandedWeyl) :
    indicesEquiv.symm x =
      leftRightToMatrix.symm
        (toMatrix (permT id IsReindexing.auto
          {εL | α α' ⊗ εR | β β' ⊗
            (fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR) x) | α' β'}ᵀ :
              ℂT[.upL, .upR])) := by
  have h : fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR)
      (indicesEquiv.symm x) =
      permT id IsReindexing.auto
        {εL | α α' ⊗ εR | β β' ⊗
          (fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR) x) | α' β'}ᵀ := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (Basis.mem_span (Basis.tensorProduct DualLeftHandedWeyl.basis DualRightHandedWeyl.basis) x)
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [Basis.tensorProduct_apply]
      refine (indicesEquiv_symm_basis i j).trans ?_
      apply permT_congr
      · funext k
        fin_cases k <;> rfl
      · rfl
    · simp only [map_zero]
    · intro t u _ _ ht hu
      simpa only [map_add] using congrArg₂ (· + ·) ht hu
    · intro r t _ ht
      simpa only [map_smul] using congrArg (r • ·) ht
  rw [← h]
  obtain ⟨M, hM⟩ := leftRightToMatrix.symm.surjective (indicesEquiv.symm x)
  rw [← hM, show fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR)
    (leftRightToMatrix.symm M) = fromMatrixT (S := complexLorentzTensor) .upL .upR M from rfl,
    toMatrix_fromMatrixT]

end Bispinor

namespace complexLorentzTensor

open TensorSpecies Tensor

/-!

### B.3. Recovering upper-index bispinors

-/

/-- Lowering and raising both indices recovers any tensor with one left-handed and one
right-handed Weyl index. -/
lemma raise_lower_weyl_indices (t : ℂT[.upL, .upR]) :
    let lowered : ℂT[.downL, .downR] := permT id IsReindexing.auto
      {εL' | α α' ⊗ εR' | β β' ⊗ t | α β}ᵀ
    {t | α β = εL | α α' ⊗ εR | β β' ⊗ lowered | α' β'}ᵀ := by
  obtain ⟨x, rfl⟩ : ∃ x : LeftHandedWeyl ⊗[ℂ] RightHandedWeyl,
      fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR) x = t := by
    obtain ⟨M, rfl⟩ := (fromMatrixT (S := complexLorentzTensor) .upL .upR).surjective t
    exact ⟨leftRightToMatrix.symm M, rfl⟩
  dsimp only
  have hl : fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR)
      (Bispinor.indicesEquiv x) =
      permT id IsReindexing.auto
        {εL' | α α' ⊗ εR' | β β' ⊗
          (fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR) x) | α β}ᵀ := by
    refine (congrArg (fromPairT (S := complexLorentzTensor) (c1 := .downL) (c2 := .downR))
      (Bispinor.indicesEquiv_apply x)).trans ?_
    exact fromMatrixT_toMatrix (S := complexLorentzTensor) (c0 := .downL) (c1 := .downR) _
  rw [← hl]
  refine (congrArg (fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR))
    (Representation.Equiv.symm_apply_apply Bispinor.indicesEquiv x).symm).trans ?_
  refine (congrArg (fromPairT (S := complexLorentzTensor) (c1 := .upL) (c2 := .upR))
    (Bispinor.indicesEquiv_symm_apply (Bispinor.indicesEquiv x))).trans ?_
  refine (fromMatrixT_toMatrix (S := complexLorentzTensor) (c0 := .upL) (c1 := .upR) _).trans ?_
  apply permT_congr
  · funext i
    fin_cases i <;> rfl
  · rfl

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
