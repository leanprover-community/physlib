/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.LieAlgebra.Basic
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
/-!
# The Lie algebra of a product of global gauge groups

The generators of the product of two global gauge groups.

## i. Overview

The Lie algebra of the product is the direct sum of the Lie algebras. A block-diagonal
matrix `diag(X₁, X₂)` of generators is a generator of the product, since the exponential of
a block-diagonal matrix is taken blockwise. Conversely, the one-parameter subgroup of a
generator of the product lies in the closed subspace of block-diagonal matrices, so the
generator, its derivative at `t = 0`, does too, and its diagonal blocks are generators.

## ii. Key results

- `GlobalGaugeGroup.exp_smul_eq_fromBlocks_of_mem_lieAlgebra_prod` : the exponential of a
  generator of the product is taken blockwise.
- `GlobalGaugeGroup.mem_lieAlgebra_prod_iff` : the generators of the product are the
  block-diagonal matrices of generators.

## iii. Table of contents

- A. The generators of the product

## iv. References

* None.

-/

@[expose] public section

open Matrix NormedSpace Topology

namespace GlobalGaugeGroup

variable {κ₁ κ₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  (G₁ : GlobalGaugeGroup κ₁) (G₂ : GlobalGaugeGroup κ₂)

/-!

## A. The generators of the product

-/

/-- A block-diagonal matrix `diag(X₁, X₂)` of generators of `G₁` and `G₂` is a generator of
  the product, since its exponential is taken blockwise. -/
lemma fromBlocks_mem_lieAlgebra_prod {X₁ : Matrix κ₁ κ₁ ℂ} {X₂ : Matrix κ₂ κ₂ ℂ}
    (hX₁ : X₁ ∈ G₁.lieAlgebra) (hX₂ : X₂ ∈ G₂.lieAlgebra) :
    fromBlocks X₁ 0 0 X₂ ∈ (G₁.prod G₂).lieAlgebra := by
  refine mem_lieAlgebra_iff.2 fun t => ?_
  obtain ⟨g₁, hg₁, h₁⟩ := mem_lieAlgebra_iff.1 hX₁ t
  obtain ⟨g₂, hg₂, h₂⟩ := mem_lieAlgebra_iff.1 hX₂ t
  refine ⟨_, (prodGroupHom G₁ G₂ (⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩)).2, ?_⟩
  simp only [prodGroupHom_val, h₁, h₂, fromBlocks_smul, smul_zero, exp_fromBlocks_zero]

/-- A generator of the product is block-diagonal. Its one-parameter subgroup lies in the
  closed subspace of block-diagonal matrices, and so does its derivative at `t = 0`. -/
lemma eq_fromBlocks_of_mem_lieAlgebra_prod {X : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ}
    (hX : X ∈ (G₁.prod G₂).lieAlgebra) : X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
  let _ : NormedRing (Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ) := Matrix.linftyOpNormedAlgebra
  -- The block-diagonal matrices, as a real subspace.
  let S : Submodule ℝ (Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ) :=
    { carrier := {M | ∀ i j, M (.inl i) (.inr j) = 0 ∧ M (.inr j) (.inl i) = 0}
      add_mem' hM hN i j := by simp [(hM i j).1, (hM i j).2, (hN i j).1, (hN i j).2]
      zero_mem' i j := by simp
      smul_mem' c M hM i j := by simp [(hM i j).1, (hM i j).2] }
  have hmem (t : ℝ) : exp (t • X) ∈ S := by
    obtain ⟨g, hg, hgX⟩ := mem_lieAlgebra_iff.1 hX t
    obtain ⟨g₁, -, g₂, -, hg₁₂⟩ := (G₁.mem_prod_iff G₂).1 hg
    rw [← hgX]
    intro i j
    simp [← hg₁₂]
  have hf := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, exp_zero, one_mul] at hf
  have hXS : X ∈ S := (Submodule.isClosed_of_finiteDimensional S).mem_of_tendsto
    hf.tendsto_slope_zero (Filter.Eventually.of_forall fun t =>
      S.smul_mem _ (S.sub_mem (hmem _) (hmem _)))
  conv_lhs => rw [← fromBlocks_toBlocks X]
  congr 1
  · ext i j
    exact (hXS i j).1
  · ext i j
    exact (hXS j i).2

/-- The diagonal blocks of a generator of the product are generators of `G₁` and `G₂`. -/
lemma toBlocks_mem_lieAlgebra_of_mem_lieAlgebra_prod {X : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ}
    (hX : X ∈ (G₁.prod G₂).lieAlgebra) :
    X.toBlocks₁₁ ∈ G₁.lieAlgebra ∧ X.toBlocks₂₂ ∈ G₂.lieAlgebra := by
  have hX' := G₁.eq_fromBlocks_of_mem_lieAlgebra_prod G₂ hX
  have key (t : ℝ) : ∃ g₁ ∈ G₁.toSubgroup, ∃ g₂ ∈ G₂.toSubgroup,
      (g₁ : Matrix κ₁ κ₁ ℂ) = exp (t • X.toBlocks₁₁) ∧
        (g₂ : Matrix κ₂ κ₂ ℂ) = exp (t • X.toBlocks₂₂) := by
    obtain ⟨g, hg, hgX⟩ := mem_lieAlgebra_iff.1 hX t
    obtain ⟨g₁, hg₁, g₂, hg₂, hg₁₂⟩ := (G₁.mem_prod_iff G₂).1 hg
    have htX : t • X = fromBlocks (t • X.toBlocks₁₁) 0 0 (t • X.toBlocks₂₂) := by
      conv_lhs => rw [hX']
      simp only [fromBlocks_smul, smul_zero]
    have h : fromBlocks (g₁ : Matrix κ₁ κ₁ ℂ) 0 0 (g₂ : Matrix κ₂ κ₂ ℂ) =
        fromBlocks (exp (t • X.toBlocks₁₁)) 0 0 (exp (t • X.toBlocks₂₂)) := by
      rw [← exp_fromBlocks_zero, ← htX, hg₁₂]
      exact hgX
    obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 h
    exact ⟨g₁, hg₁, g₂, hg₂, h₁, h₂⟩
  refine ⟨mem_lieAlgebra_iff.2 fun t => ?_, mem_lieAlgebra_iff.2 fun t => ?_⟩
  · obtain ⟨g₁, hg₁, -, -, h₁, -⟩ := key t
    exact ⟨g₁, hg₁, h₁⟩
  · obtain ⟨-, -, g₂, hg₂, -, h₂⟩ := key t
    exact ⟨g₂, hg₂, h₂⟩

/-- The exponential of a generator of the product is the block-diagonal matrix of the
  exponentials of its diagonal blocks. -/
lemma exp_smul_eq_fromBlocks_of_mem_lieAlgebra_prod {X : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ}
    (hX : X ∈ (G₁.prod G₂).lieAlgebra) (t : ℝ) :
    exp (t • X) = fromBlocks (exp (t • X.toBlocks₁₁)) 0 0 (exp (t • X.toBlocks₂₂)) := by
  conv_lhs => rw [G₁.eq_fromBlocks_of_mem_lieAlgebra_prod G₂ hX]
  rw [fromBlocks_smul, smul_zero, smul_zero, exp_fromBlocks_zero]

/-- The generators of the product of global gauge groups are the block-diagonal matrices
  `diag(X₁, X₂)` with `X₁` a generator of `G₁` and `X₂` a generator of `G₂`. -/
lemma mem_lieAlgebra_prod_iff {X : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ} :
    X ∈ (G₁.prod G₂).lieAlgebra ↔
      ∃ X₁ ∈ G₁.lieAlgebra, ∃ X₂ ∈ G₂.lieAlgebra, X = fromBlocks X₁ 0 0 X₂ := by
  refine ⟨fun hX => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := G₁.toBlocks_mem_lieAlgebra_of_mem_lieAlgebra_prod G₂ hX
    exact ⟨_, h₁, _, h₂, G₁.eq_fromBlocks_of_mem_lieAlgebra_prod G₂ hX⟩
  · rintro ⟨X₁, hX₁, X₂, hX₂, rfl⟩
    exact G₁.fromBlocks_mem_lieAlgebra_prod G₂ hX₁ hX₂

end GlobalGaugeGroup
