/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Physlib.Mathematics.Tensors.Basis
public import Physlib.Mathematics.Tensors.PairedSpaces
public import Physlib.Relativity.Tensors.RealTensor.Representation.Contraction
/-!

# The species of real Lorentz tensors

The tensor species whose vectors are `Lorentz.Vector d` and whose covectors are
`Lorentz.CoVector d`.

## i. Overview

`Lorentz.realSpecies d` is a species (`Physlib/Mathematics/Tensors/Species.lean`) with one kind of
index. The vector space of `.up` is `Lorentz.Vector d` with `Lorentz.Vector.rep`, and that of
`.down` is `Lorentz.CoVector d` with `Lorentz.CoVector.rep`. The pairing is
`Lorentz.Vector.contract`, `u ⊗ α ↦ u^μ α_μ`, perfect by the two bases (A). The bases
`realBases d` are `Lorentz.Vector.basis` and `Lorentz.CoVector.basis`, labelled by `Fin 1 ⊕ Fin d`
(B).

## ii. Key results

- `Lorentz.realSpecies` : the species of real Lorentz tensors in `1 + d` dimensions.
- `Lorentz.realBases` : the standard bases `Lorentz.Vector.basis` and `Lorentz.CoVector.basis`.

## iii. Table of contents

- A. The species
- B. The standard bases

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

noncomputable section

open TensorProduct

namespace Lorentz

variable {d : ℕ}

/-!

## A. The species

The species is an `abbrev`, so its representations at `.up` and `.down` are `Lorentz.Vector.rep` and
`Lorentz.CoVector.rep`. Its contraction is `Lorentz.Vector.contract` at `.up` and
`Lorentz.CoVector.contract` at `.down` (`realSpecies_contr_up_tmul`, `realSpecies_contr_down_tmul`).
These lemmas and those of B mark their types `no_index`, as the implementation note of
`Physlib/Mathematics/Tensors/Species.lean` (A) explains.

-/

/-- The species of real Lorentz tensors, with `Lorentz.Vector d` at `.up` and
`Lorentz.CoVector d` at `.down`, and the pairing `Lorentz.Vector.contract`. -/
abbrev realSpecies (d : ℕ) :
    Tensor.Species ℝ (LorentzGroup d) Unit
      (Tensor.Species.PairedSpaces (fun _ => Vector d) fun _ => CoVector d) where
  rep
    | ⟨_, .up⟩ => Vector.rep
    | ⟨_, .down⟩ => CoVector.rep
  pairing _ := Vector.contract
  isPerfPair _ := .of_basis _ Vector.basis CoVector.basis Vector.contract_basis

/-- The contraction at `up` is `Lorentz.Vector.contract`. -/
@[simp low] lemma realSpecies_contr_up_tmul (κ : Unit) (u : Vector d) (α : CoVector d) :
    @DFunLike.coe (no_index _) (no_index _) _ _ ((realSpecies d).contr ⟨κ, .up⟩)
      (no_index (u ⊗ₜ α)) = Vector.contract (u ⊗ₜ α) := rfl

/-- The contraction at `down` is `Lorentz.CoVector.contract`. -/
@[simp low] lemma realSpecies_contr_down_tmul (κ : Unit) (α : CoVector d) (u : Vector d) :
    @DFunLike.coe (no_index _) (no_index _) _ _ ((realSpecies d).contr ⟨κ, .down⟩)
      (no_index (α ⊗ₜ u)) = CoVector.contract (α ⊗ₜ u) :=
  Vector.contract_eq_coVector_contract u α

/-!

## B. The standard bases

`Lorentz.realBases d` takes the bases `Lorentz.Vector.basis` and `Lorentz.CoVector.basis`. In them
the components of `u` and `α` are `u μ` and `α μ` (`realBases_repr_up`, `realBases_repr_down`), and
the matrix of `Λ` is `Λ` at `.up` and `(Λ⁻¹)ᵀ` at `.down` (`realBases_toMatrix_rep_up`,
`realBases_toMatrix_rep_down`).

-/

/-- The standard bases `Lorentz.Vector.basis` and `Lorentz.CoVector.basis`, labelled by
`Fin 1 ⊕ Fin d`. -/
def realBases (d : ℕ) : (realSpecies d).DualBases fun _ => Fin 1 ⊕ Fin d where
  basis
    | ⟨_, .up⟩ => Vector.basis
    | ⟨_, .down⟩ => CoVector.basis
  down_map_toDual κ :=
    (realSpecies d).map_toDual_dual_eq_dualBasis ⟨κ, .up⟩ _ _ Vector.contract_basis

/-- The components of `u` in `realBases d` are its coordinates, `u^μ = u μ`. -/
@[simp low] lemma realBases_repr_up (κ : Unit) (u : Vector d) (μ : Fin 1 ⊕ Fin d) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      ((realBases d).basis ⟨κ, .up⟩).repr u) μ = u μ :=
  Vector.basis_repr_apply u μ

/-- The components of `α` in `realBases d` are its coordinates, `α_μ = α μ`. -/
@[simp low] lemma realBases_repr_down (κ : Unit) (α : CoVector d) (μ : Fin 1 ⊕ Fin d) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (@DFunLike.coe (no_index _) (no_index _) _ _
      ((realBases d).basis ⟨κ, .down⟩).repr α) μ = α μ :=
  CoVector.basis_repr_apply α μ

/-- The matrix of `Λ` at `.up` in `realBases d` is `Λ`. -/
@[simp low] lemma realBases_toMatrix_rep_up (κ : Unit) (Λ : LorentzGroup d) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        ((realBases d).basis ⟨κ, .up⟩) ((realBases d).basis ⟨κ, .up⟩))
      (no_index ((realSpecies d).rep ⟨κ, .up⟩ Λ)) = Λ.1 :=
  Vector.rep_toMatrix d Λ

/-- The matrix of `Λ` at `.down` in `realBases d` is the transpose of `Λ⁻¹`. -/
@[simp low] lemma realBases_toMatrix_rep_down (κ : Unit) (Λ : LorentzGroup d) :
    @DFunLike.coe (no_index _) (no_index _) _ _
      (@LinearMap.toMatrix _ _ (no_index _) (no_index _) _ _ _ (no_index _) (no_index _) _ _ _ _
        ((realBases d).basis ⟨κ, .down⟩) ((realBases d).basis ⟨κ, .down⟩))
      (no_index ((realSpecies d).rep ⟨κ, .down⟩ Λ)) = Λ.1⁻¹.transpose :=
  CoVector.rep_toMatrix d Λ

end Lorentz
