/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Physlib.Mathematics.Tensors.Basis
public import Physlib.Mathematics.Tensors.PairedSpaces
public import Physlib.Relativity.Fermions.Weyl.Contraction
public import Physlib.Relativity.Tensors.ComplexTensor.Vector.Contraction
/-!

# The species of complex Lorentz tensors

The tensor species of `SL(2, ℂ)` with complex Lorentz vectors and left- and right-handed Weyl
fermions.

## i. Overview

`Lorentz.complexSpecies` is a species (`Physlib/Mathematics/Tensors/Species.lean`) over `ℂ` with the
group `SL(2, ℂ)` and three kinds of index, `Lorentz.ComplexKind`. A complex vector index has
`Lorentz.ComplexVector` up and `Lorentz.ComplexCoVector` down. A left-handed Weyl index has
`LeftHandedWeyl` up and `DualLeftHandedWeyl` down, and a right-handed Weyl index has
`RightHandedWeyl` up and `DualRightHandedWeyl` down. The six types are structures, so Lean tells
them apart. The species pairs each kind by the contraction `contr` of a vector with its dual,
perfect by the bases `basis` of the six types (A). The bases `complexBases` are added in (B).

## ii. Key results

- `Lorentz.ComplexKind` : the kinds of index of complex Lorentz tensors.
- `Lorentz.complexSpecies` : the species of complex Lorentz tensors.
- `Lorentz.complexBases` : the standard bases `basis` of the six types.

## iii. Table of contents

- A. The species
- B. The standard bases

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

noncomputable section

open TensorProduct MatrixGroups Fermion

namespace Lorentz

/-!

## A. The species

The species is an `abbrev`, so its representations at a written-out color are those of its vector
spaces, such as `LeftHandedWeyl.rep` on `LeftHandedWeyl`, and the `complexSpecies_contr_*` lemmas
rewrite its contraction at every color to the contraction of those vector spaces. These lemmas and
those of B mark their types `no_index`, as the implementation note of
`Physlib/Mathematics/Tensors/Species.lean` (A) explains.

-/

/-- The kinds of index of complex Lorentz tensors. -/
inductive ComplexKind
  /-- A complex Lorentz vector index. -/
  | vec
  /-- A left-handed Weyl spinor index, undotted as in `ψ^a`. -/
  | leftHanded
  /-- A right-handed Weyl spinor index, dotted as in `ψ^{dot a}`. -/
  | rightHanded
deriving DecidableEq

/-- The vector space of an upper index of each kind. -/
abbrev ComplexKind.Up : ComplexKind → Type
  | .vec => ComplexVector
  | .leftHanded => LeftHandedWeyl
  | .rightHanded => RightHandedWeyl

/-- The vector space of a lower index of each kind. -/
abbrev ComplexKind.Down : ComplexKind → Type
  | .vec => ComplexCoVector
  | .leftHanded => DualLeftHandedWeyl
  | .rightHanded => DualRightHandedWeyl

/-- The vector spaces of upper indices are additive groups. -/
instance : ∀ κ : ComplexKind, AddCommGroup κ.Up := fun κ => by cases κ <;> infer_instance

/-- The vector spaces of upper indices are complex vector spaces. -/
instance : ∀ κ : ComplexKind, Module ℂ κ.Up := fun κ => by cases κ <;> infer_instance

/-- The vector spaces of lower indices are additive groups. -/
instance : ∀ κ : ComplexKind, AddCommGroup κ.Down := fun κ => by cases κ <;> infer_instance

/-- The vector spaces of lower indices are complex vector spaces. -/
instance : ∀ κ : ComplexKind, Module ℂ κ.Down := fun κ => by cases κ <;> infer_instance

/-- The vector spaces of upper indices are finite-dimensional. -/
instance : ∀ κ : ComplexKind, Module.Finite ℂ κ.Up := fun κ => by cases κ <;> infer_instance

/-- The vector spaces of lower indices are finite-dimensional. -/
instance : ∀ κ : ComplexKind, Module.Finite ℂ κ.Down := fun κ => by cases κ <;> infer_instance

/-- The labels of the basis of each kind, `Fin 1 ⊕ Fin 3` for vectors and `Fin 2` for Weyl
fermions. -/
abbrev ComplexKind.basisIdx : ComplexKind → Type
  | .vec => Fin 1 ⊕ Fin 3
  | .leftHanded => Fin 2
  | .rightHanded => Fin 2

/-- The labels of each kind are finitely many. -/
instance : ∀ κ : ComplexKind, Fintype κ.basisIdx := fun κ => by cases κ <;> infer_instance

/-- The labels of each kind have decidable equality. -/
instance : ∀ κ : ComplexKind, DecidableEq κ.basisIdx := fun κ => by cases κ <;> infer_instance

/-- The species of complex Lorentz tensors, with the vector spaces, representations of `SL(2, ℂ)`,
and contractions of complex Lorentz vectors, Weyl fermions and their duals. -/
abbrev complexSpecies : Tensor.Species ℂ SL(2, ℂ) ComplexKind
    (Tensor.Species.PairedSpaces ComplexKind.Up ComplexKind.Down) where
  rep
    | ⟨κ, .up⟩ => match κ with
      | .vec => ComplexVector.SL2CRep
      | .leftHanded => LeftHandedWeyl.rep
      | .rightHanded => RightHandedWeyl.rep
    | ⟨κ, .down⟩ => match κ with
      | .vec => ComplexCoVector.SL2CRep
      | .leftHanded => DualLeftHandedWeyl.rep
      | .rightHanded => DualRightHandedWeyl.rep
  pairing
    | .vec => ComplexVector.contr
    | .leftHanded => LeftHandedWeyl.contr
    | .rightHanded => RightHandedWeyl.contr
  isPerfPair
    | .vec => .of_basis _ ComplexVector.basis ComplexCoVector.basis ComplexVector.contr_basis'
    | .leftHanded =>
      .of_basis _ LeftHandedWeyl.basis DualLeftHandedWeyl.basis fun i j =>
        (LeftHandedWeyl.contr_basis i j).trans (if_congr Fin.ext_iff.symm rfl rfl)
    | .rightHanded =>
      .of_basis _ RightHandedWeyl.basis DualRightHandedWeyl.basis fun i j =>
        (RightHandedWeyl.contr_basis i j).trans (if_congr Fin.ext_iff.symm rfl rfl)

/-- The contraction of complex Lorentz vectors is `ComplexVector.contr`, applied to `u ⊗ α`. -/
@[simp low] lemma complexSpecies_contr_vec_up_tmul (u : ComplexVector) (α : ComplexCoVector) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (complexSpecies.contr ⟨.vec, .up⟩)
      (no_index (u ⊗ₜ α)) = ComplexVector.contr (u ⊗ₜ α) := rfl

/-- The contraction of left-handed Weyl fermions is `LeftHandedWeyl.contr`, applied to `ψ ⊗ φ`. -/
@[simp low] lemma complexSpecies_contr_leftHanded_up_tmul (ψ : LeftHandedWeyl)
    (φ : DualLeftHandedWeyl) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (complexSpecies.contr ⟨.leftHanded, .up⟩)
      (no_index (ψ ⊗ₜ φ)) = LeftHandedWeyl.contr (ψ ⊗ₜ φ) := rfl

/-- The contraction of right-handed Weyl fermions is `RightHandedWeyl.contr`, applied to `ψ ⊗ φ`. -/
@[simp low] lemma complexSpecies_contr_rightHanded_up_tmul (ψ : RightHandedWeyl)
    (φ : DualRightHandedWeyl) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (complexSpecies.contr ⟨.rightHanded, .up⟩)
      (no_index (ψ ⊗ₜ φ)) = RightHandedWeyl.contr (ψ ⊗ₜ φ) := rfl

/-- The contraction at `⟨vec, down⟩` is `ComplexCoVector.contr`, applied to `α ⊗ u`. -/
@[simp low] lemma complexSpecies_contr_vec_down_tmul (α : ComplexCoVector) (u : ComplexVector) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (complexSpecies.contr ⟨.vec, .down⟩)
      (no_index (α ⊗ₜ u)) = ComplexCoVector.contr (α ⊗ₜ u) :=
  ComplexVector.contr_tmul_symm u α

/-- The contraction at `⟨leftHanded, down⟩` is `DualLeftHandedWeyl.contr`, applied to `φ ⊗ ψ`. -/
@[simp low] lemma complexSpecies_contr_leftHanded_down_tmul (φ : DualLeftHandedWeyl)
    (ψ : LeftHandedWeyl) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (complexSpecies.contr ⟨.leftHanded, .down⟩)
      (no_index (φ ⊗ₜ ψ)) = DualLeftHandedWeyl.contr (φ ⊗ₜ ψ) :=
  LeftHandedWeyl.contr_tmul_symm ψ φ

/-- The contraction at `⟨rightHanded, down⟩` is `DualRightHandedWeyl.contr`, applied to `φ ⊗ ψ`. -/
@[simp low] lemma complexSpecies_contr_rightHanded_down_tmul (φ : DualRightHandedWeyl)
    (ψ : RightHandedWeyl) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (complexSpecies.contr ⟨.rightHanded, .down⟩)
      (no_index (φ ⊗ₜ ψ)) = DualRightHandedWeyl.contr (φ ⊗ₜ ψ) :=
  RightHandedWeyl.contr_tmul_symm ψ φ

/-!

## B. The standard bases

`Lorentz.complexBases` takes the bases `basis` of the six types. The `simp` lemmas
`complexBases_repr_*` give the components in them, `u.val μ`, and `complexBases_toMatrix_rep_*` give
the matrices of `M`.

-/

/-- The standard bases `basis` of the six vector spaces. -/
def complexBases : complexSpecies.DualBases ComplexKind.basisIdx where
  basis
    | ⟨.vec, .up⟩ => ComplexVector.basis
    | ⟨.vec, .down⟩ => ComplexCoVector.basis
    | ⟨.leftHanded, .up⟩ => LeftHandedWeyl.basis
    | ⟨.leftHanded, .down⟩ => DualLeftHandedWeyl.basis
    | ⟨.rightHanded, .up⟩ => RightHandedWeyl.basis
    | ⟨.rightHanded, .down⟩ => DualRightHandedWeyl.basis
  down_map_toDual
    | .vec => complexSpecies.map_toDual_dual_eq_dualBasis ⟨.vec, .up⟩ _ _ ComplexVector.contr_basis'
    | .leftHanded => complexSpecies.map_toDual_dual_eq_dualBasis ⟨.leftHanded, .up⟩ _ _
      fun i j => (LeftHandedWeyl.contr_basis i j).trans (if_congr Fin.ext_iff.symm rfl rfl)
    | .rightHanded => complexSpecies.map_toDual_dual_eq_dualBasis ⟨.rightHanded, .up⟩ _ _
      fun i j => (RightHandedWeyl.contr_basis i j).trans (if_congr Fin.ext_iff.symm rfl rfl)

/-- The components in `complexBases` at `⟨vec, up⟩` are the coordinates, `u.val μ`. -/
@[simp low] lemma complexBases_repr_vec_up (u : ComplexVector) (μ : ComplexKind.basisIdx .vec) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      (complexBases.basis ⟨.vec, .up⟩).repr u) μ = u.val μ := rfl

/-- The components in `complexBases` at `⟨vec, down⟩` are the coordinates, `α.val μ`. -/
@[simp low] lemma complexBases_repr_vec_down (α : ComplexCoVector) (μ : ComplexKind.basisIdx .vec) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      (complexBases.basis ⟨.vec, .down⟩).repr α) μ = α.val μ := rfl

/-- The components in `complexBases` at `⟨leftHanded, up⟩` are the coordinates, `u.val μ`. -/
@[simp low] lemma complexBases_repr_leftHanded_up (u : LeftHandedWeyl)
    (μ : ComplexKind.basisIdx .leftHanded) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      (complexBases.basis ⟨.leftHanded, .up⟩).repr u) μ = u.val μ := rfl

/-- The components in `complexBases` at `⟨leftHanded, down⟩` are the coordinates, `α.val μ`. -/
@[simp low] lemma complexBases_repr_leftHanded_down (α : DualLeftHandedWeyl)
    (μ : ComplexKind.basisIdx .leftHanded) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      (complexBases.basis ⟨.leftHanded, .down⟩).repr α) μ = α.val μ := rfl

/-- The components in `complexBases` at `⟨rightHanded, up⟩` are the coordinates, `u.val μ`. -/
@[simp low] lemma complexBases_repr_rightHanded_up (u : RightHandedWeyl)
    (μ : ComplexKind.basisIdx .rightHanded) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      (complexBases.basis ⟨.rightHanded, .up⟩).repr u) μ = u.val μ := rfl

/-- The components in `complexBases` at `⟨rightHanded, down⟩` are the coordinates, `α.val μ`. -/
@[simp low] lemma complexBases_repr_rightHanded_down (α : DualRightHandedWeyl)
    (μ : ComplexKind.basisIdx .rightHanded) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      (complexBases.basis ⟨.rightHanded, .down⟩).repr α) μ = α.val μ := rfl

/-- The matrix of `M` at `⟨vec, up⟩` in `complexBases`. -/
@[simp low] lemma complexBases_toMatrix_rep_vec_up (M : SL(2,ℂ)) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        (complexBases.basis ⟨.vec, .up⟩) (complexBases.basis ⟨.vec, .up⟩))
      (no_index (complexSpecies.rep ⟨.vec, .up⟩ M)) =
        LorentzGroup.toComplex (SL2C.toLorentzGroup M) :=
  Matrix.ext fun i j => ComplexVector.basis_ρ_apply M i j

/-- The matrix of `M` at `⟨vec, down⟩` in `complexBases`. -/
@[simp low] lemma complexBases_toMatrix_rep_vec_down (M : SL(2,ℂ)) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        (complexBases.basis ⟨.vec, .down⟩) (complexBases.basis ⟨.vec, .down⟩))
      (no_index (complexSpecies.rep ⟨.vec, .down⟩ M)) =
        (LorentzGroup.toComplex (SL2C.toLorentzGroup M))⁻¹.transpose :=
  Matrix.ext fun i j => ComplexCoVector.basis_ρ_apply M i j

/-- The matrix of `M` at `⟨leftHanded, up⟩` in `complexBases`. -/
@[simp low] lemma complexBases_toMatrix_rep_leftHanded_up (M : SL(2,ℂ)) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        (complexBases.basis ⟨.leftHanded, .up⟩) (complexBases.basis ⟨.leftHanded, .up⟩))
      (no_index (complexSpecies.rep ⟨.leftHanded, .up⟩ M)) = M.1 :=
  LeftHandedWeyl.rep_toMatrix M

/-- The matrix of `M` at `⟨leftHanded, down⟩` in `complexBases`. -/
@[simp low] lemma complexBases_toMatrix_rep_leftHanded_down (M : SL(2,ℂ)) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        (complexBases.basis ⟨.leftHanded, .down⟩) (complexBases.basis ⟨.leftHanded, .down⟩))
      (no_index (complexSpecies.rep ⟨.leftHanded, .down⟩ M)) = (M.1⁻¹).transpose :=
  DualLeftHandedWeyl.rep_toMatrix M

/-- The matrix of `M` at `⟨rightHanded, up⟩` in `complexBases`. -/
@[simp low] lemma complexBases_toMatrix_rep_rightHanded_up (M : SL(2,ℂ)) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        (complexBases.basis ⟨.rightHanded, .up⟩) (complexBases.basis ⟨.rightHanded, .up⟩))
      (no_index (complexSpecies.rep ⟨.rightHanded, .up⟩ M)) = M.1.map star :=
  RightHandedWeyl.rep_toMatrix M

/-- The matrix of `M` at `⟨rightHanded, down⟩` in `complexBases`. -/
@[simp low] lemma complexBases_toMatrix_rep_rightHanded_down (M : SL(2,ℂ)) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        (complexBases.basis ⟨.rightHanded, .down⟩) (complexBases.basis ⟨.rightHanded, .down⟩))
      (no_index (complexSpecies.rep ⟨.rightHanded, .down⟩ M)) = (M.1⁻¹).conjTranspose :=
  DualRightHandedWeyl.rep_toMatrix M

end Lorentz
