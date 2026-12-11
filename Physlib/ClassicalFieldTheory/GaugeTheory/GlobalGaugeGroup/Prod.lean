/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Mathlib.Topology.Algebra.Group.Units
/-!
# The product of global gauge groups

The product of two global gauge groups as a group of block-diagonal matrices.

## i. Overview

When two fields transform independently under gauge groups `G₁` and `G₂`, a pair of
transformations acts on their direct sum by the block-diagonal matrix `diag(g₁, g₂)`. These
matrices form the product gauge group.

## ii. Key results

- `GlobalGaugeGroup.prod` : the product of two global gauge groups.
- `GlobalGaugeGroup.mem_prod_iff` : an invertible matrix lies in the product exactly when it
  is `diag(g₁, g₂)` with `g₁ ∈ G₁` and `g₂ ∈ G₂`.
- `GlobalGaugeGroup.prodGroupEquiv` : the isomorphism with the group of pairs of elements of
  the two groups.

## iii. Table of contents

- A. The product of two groups
- B. Elements as pairs

## iv. References

* None.

-/

@[expose] public section

open Matrix Topology

namespace GlobalGaugeGroup

variable {κ₁ κ₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  (G₁ : GlobalGaugeGroup κ₁) (G₂ : GlobalGaugeGroup κ₂)

/-!

## A. The product of two groups

-/

/-- The product of two global gauge groups `G₁` and `G₂`, made of the block-diagonal matrices
  `diag(g₁, g₂)` with `g₁ ∈ G₁` and `g₂ ∈ G₂`. -/
def prod : GlobalGaugeGroup (κ₁ ⊕ κ₂) where
  toSubgroup := (G₁.toSubgroup.prod G₂.toSubgroup).map <|
    (Units.map
      { toFun A := fromBlocks A.1 0 0 A.2
        map_one' := fromBlocks_one
        map_mul' A B := by simp [fromBlocks_multiply] :
        Matrix κ₁ κ₁ ℂ × Matrix κ₂ κ₂ ℂ →* Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ}).comp
      MulEquiv.prodUnits.symm.toMonoidHom
  isClosed' := by
    change IsClosed ((Subgroup.map _ _ : Subgroup (GeneralLinearGroup (κ₁ ⊕ κ₂) ℂ)) :
      Set (GeneralLinearGroup (κ₁ ⊕ κ₂) ℂ))
    rw [Subgroup.coe_map, Subgroup.coe_prod]
    refine IsClosedEmbedding.isClosedMap ?_ _ (G₁.isClosed'.prod G₂.isClosed')
    rw [MonoidHom.coe_comp]
    refine (IsClosedEmbedding.units_map ?_).comp (Homeomorph.prodUnits).symm.isClosedEmbedding
    exact Function.LeftInverse.isClosedEmbedding (f := fun M => (M.toBlocks₁₁, M.toBlocks₂₂))
      (fun A => by simp)
      ((continuous_matrix fun _ _ => continuous_id.matrix_elem _ _).prodMk
        (continuous_matrix fun _ _ => continuous_id.matrix_elem _ _))
      (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd)

/-- An invertible matrix lies in the product exactly when it is `diag(g₁, g₂)` with
  `g₁ ∈ G₁` and `g₂ ∈ G₂`. -/
lemma mem_prod_iff {g : GeneralLinearGroup (κ₁ ⊕ κ₂) ℂ} :
    g ∈ (G₁.prod G₂).toSubgroup ↔ ∃ g₁ ∈ G₁.toSubgroup, ∃ g₂ ∈ G₂.toSubgroup,
      fromBlocks (g₁ : Matrix κ₁ κ₁ ℂ) 0 0 (g₂ : Matrix κ₂ κ₂ ℂ) = g := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, ⟨hg₁, hg₂⟩, rfl⟩
    exact ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  · rintro ⟨g₁, hg₁, g₂, hg₂, h⟩
    exact ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, Units.ext h⟩

/-!

## B. Elements as pairs

-/

/-- The pair `(g₁, g₂)` as the element `diag(g₁, g₂)` of the product. -/
def prodGroupHom : G₁.toSubgroup × G₂.toSubgroup →* (G₁.prod G₂).toSubgroup :=
  (MonoidHom.subgroupMap _ _).comp
    (Subgroup.prodEquiv G₁.toSubgroup G₂.toSubgroup).symm.toMonoidHom

@[simp]
lemma prodGroupHom_val (g : G₁.toSubgroup × G₂.toSubgroup) :
    (((prodGroupHom G₁ G₂ g : (G₁.prod G₂).toSubgroup) : GeneralLinearGroup (κ₁ ⊕ κ₂) ℂ) :
      Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ) = fromBlocks ((g.1 : GeneralLinearGroup κ₁ ℂ) :
        Matrix κ₁ κ₁ ℂ) 0 0 ((g.2 : GeneralLinearGroup κ₂ ℂ) : Matrix κ₂ κ₂ ℂ) := rfl

/-- Every element of the product is a block-diagonal matrix `diag(g₁, g₂)`. -/
lemma prodGroupHom_surjective : Function.Surjective (prodGroupHom G₁ G₂) :=
  (MonoidHom.subgroupMap_surjective _ _).comp
    (Subgroup.prodEquiv G₁.toSubgroup G₂.toSubgroup).symm.surjective

/-- A block-diagonal matrix determines its two blocks. -/
lemma prodGroupHom_injective : Function.Injective (prodGroupHom G₁ G₂) := fun g h hgh => by
  obtain ⟨h1, -, -, h2⟩ := fromBlocks_inj.1 (congrArg (fun x =>
    ((x.1 : GeneralLinearGroup (κ₁ ⊕ κ₂) ℂ) : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ)) hgh)
  exact Prod.ext (Subtype.ext (Units.ext h1)) (Subtype.ext (Units.ext h2))

/-- The isomorphism taking each pair `(g₁, g₂)` to the element `diag(g₁, g₂)` of the
  product. -/
noncomputable def prodGroupEquiv : G₁.toSubgroup × G₂.toSubgroup ≃* (G₁.prod G₂).toSubgroup :=
  MulEquiv.ofBijective (prodGroupHom G₁ G₂)
    ⟨prodGroupHom_injective G₁ G₂, prodGroupHom_surjective G₁ G₂⟩

@[simp]
lemma prodGroupEquiv_apply (g : G₁.toSubgroup × G₂.toSubgroup) :
    prodGroupEquiv G₁ G₂ g = prodGroupHom G₁ G₂ g := rfl

end GlobalGaugeGroup
