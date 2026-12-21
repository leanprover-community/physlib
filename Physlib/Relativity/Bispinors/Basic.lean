/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.Bispinors.Pauli.ToTensor
/-!
# Bispinors

The Pauli matrices convert complex Lorentz vectors and covectors into bispinors.

## i. Overview

Here a bispinor has one left-handed and one right-handed Weyl index. Raising and lowering
these indices allows contractions with other spinor tensors while preserving the encoded
Lorentz vector or covector.

## ii. Key results

- `weylIndicesEquiv` identifies bispinors with upper and lower Weyl indices.
- `raise_lower_weyl_indices` recovers a bispinor after lowering and raising both indices.
- `contrBispinorUp_eq_metric_contr_contrBispinorDown` recovers the upper Weyl indices for a vector.
- `coBispinorUp_eq_metric_contr_coBispinorDown` gives the corresponding formula for a covector.

## iii. Table of contents

- A. Bispinors from Lorentz vectors and covectors
- B. Raising and lowering the Weyl indices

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

/-!

## B. Raising and lowering the Weyl indices

The canonical index maps contract the first slot of each metric. The raising formula uses
the second slot of each upper-index metric, giving two minus signs by antisymmetry. These
cancel, and the contractions of the two distinct indices commute.

-/

/-- The linear equivalence lowering both indices of a bispinor with one left-handed and one
right-handed Weyl index. -/
def weylIndicesEquiv : ℂT[.upL, .upR] ≃ₗ[ℂ] ℂT[.downL, .downR] :=
  (toDualAtIndex 1).trans ((toDualAtIndex 0).trans {
    toFun := permT id IsReindexing.auto
    invFun := permT id IsReindexing.auto
    left_inv t := (permT_permT _ _ t).trans (permT_id_self t)
    right_inv t := (permT_permT _ _ t).trans (permT_id_self t)
    map_add' := map_add _
    map_smul' := map_smul _ })

private lemma weylIndicesEquiv_basis (b : ComponentIdx ![Color.upL, Color.upR]) :
    let f : ComponentIdx ![Color.upL, Color.upR] → GaussianInt := fun a => if b = a then 1 else 0
    weylIndicesEquiv (ofGaussianInt f) =
      (permT id IsReindexing.auto {εL' | α α' ⊗ εR' | β β' ⊗ (ofGaussianInt f) | α β}ᵀ :
        ℂT[.downL, .downR]) := by
  intro f
  have hr := toDualMapAtIndex_ofGaussianInt (c := ![Color.upL, Color.upR]) 1 _
    dualRightMetric_eq_ofGaussianInt f
  have hl := toDualMapAtIndex_ofGaussianInt
    (c := Function.update ![Color.upL, Color.upR] 1
      (complexLorentzTensor.τ (![Color.upL, Color.upR] 1))) 0 _ dualLeftMetric_eq_ofGaussianInt
  rw [show weylIndicesEquiv (ofGaussianInt f) = permT id IsReindexing.auto
    (toDualMapAtIndex 0 (toDualMapAtIndex 1 (ofGaussianInt f))) from rfl]
  refine (congrArg (fun u => (permT id IsReindexing.auto (toDualMapAtIndex 0 u) :
    ℂT[.downL, .downR])) hr).trans ?_
  refine (congrArg (permT id _) (hl _)).trans ?_
  rw [dualLeftMetric_eq_ofGaussianInt, dualRightMetric_eq_ofGaussianInt]
  simp only [prodT_ofGaussianInt_ofGaussianInt, contrT_ofGaussianInt, permT_ofGaussianInt]
  refine congrArg ofGaussianInt (funext fun a => ?_)
  dsimp only [f]
  clear hr hl
  revert b a
  decide +kernel

/-- The forward map lowers both indices by contracting the lower-index Weyl metrics. -/
lemma weylIndicesEquiv_apply (t : ℂT[.upL, .upR]) :
    weylIndicesEquiv t =
      permT id IsReindexing.auto {εL' | α α' ⊗ εR' | β β' ⊗ t | α β}ᵀ := by
  induction t using Tensor.induction_on_basis with
  | h b =>
    rw [basis_eq_ofGaussianInt]
    exact weylIndicesEquiv_basis b
  | hzero => simp only [map_zero]
  | hsmul r t ht => simpa only [map_smul] using congrArg (r • ·) ht
  | hadd t u ht hu => simpa only [map_add] using congrArg₂ (· + ·) ht hu

private lemma weylIndicesEquiv_symm_basis (b : ComponentIdx ![Color.downL, Color.downR]) :
    let f : ComponentIdx ![Color.downL, Color.downR] → GaussianInt :=
      fun a => if b = a then 1 else 0
    weylIndicesEquiv.symm (ofGaussianInt f) =
      (permT id IsReindexing.auto {εL | α α' ⊗ εR | β β' ⊗ (ofGaussianInt f) | α' β'}ᵀ :
        ℂT[.upL, .upR]) := by
  intro f
  let c : Fin 2 → Color := ![.upL, .upR]
  let d := Function.update c 1 (complexLorentzTensor.τ (c 1))
  let e := Function.update d 0 (complexLorentzTensor.τ (d 0))
  rw [show weylIndicesEquiv.symm (ofGaussianInt f) =
      (permT id IsReindexing.auto
        (crossToSlot (c := d) 1 0 (by decide) εR
          (permT id IsReindexing.auto
            (crossToSlot (c := e) 0 0 (by decide) εL
              (permT id IsReindexing.auto (ofGaussianInt f))))) :
        ℂT[.upL, .upR]) from rfl]
  rw [leftMetric_eq_ofGaussianInt, rightMetric_eq_ofGaussianInt]
  simp only [crossToSlot_ofGaussianInt, prodT_ofGaussianInt_ofGaussianInt,
    contrT_ofGaussianInt, permT_ofGaussianInt]
  refine congrArg ofGaussianInt (funext fun a => ?_)
  dsimp only [f, c, d, e]
  revert b a
  decide +kernel

/-- The inverse map raises both indices by contracting the upper-index Weyl metrics. -/
lemma weylIndicesEquiv_symm_apply (t : ℂT[.downL, .downR]) :
    weylIndicesEquiv.symm t =
      permT id IsReindexing.auto {εL | α α' ⊗ εR | β β' ⊗ t | α' β'}ᵀ := by
  induction t using Tensor.induction_on_basis with
  | h b =>
    rw [basis_eq_ofGaussianInt]
    exact weylIndicesEquiv_symm_basis b
  | hzero => simp only [map_zero]
  | hsmul r t ht => simpa only [map_smul] using congrArg (r • ·) ht
  | hadd t u ht hu => simpa only [map_add] using congrArg₂ (· + ·) ht hu

/-- Lowering and raising both indices recovers any tensor with one left-handed and one
right-handed Weyl index. -/
lemma raise_lower_weyl_indices (t : ℂT[.upL, .upR]) :
    let lowered : ℂT[.downL, .downR] := permT id IsReindexing.auto
      {εL' | α α' ⊗ εR' | β β' ⊗ t | α β}ᵀ
    {t | α β = εL | α α' ⊗ εR | β β' ⊗ lowered | α' β'}ᵀ := by
  dsimp only
  refine (weylIndicesEquiv.symm_apply_apply t).symm.trans ?_
  rw [weylIndicesEquiv_symm_apply, weylIndicesEquiv_apply]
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
