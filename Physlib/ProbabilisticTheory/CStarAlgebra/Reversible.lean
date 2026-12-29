/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Physlib.ProbabilisticTheory.CStarAlgebra.CompletelyPositive

/-!
# Reversible transformations of C⋆-algebras

Reversible transformations that are completely positive in both directions are ⋆-isomorphisms.

## i. Overview

A reversible transformation can be undone by another transformation. If both are completely
positive it is a ⋆-isomorphism of the operator algebras. Every ⋆-isomorphism is such a
transformation.

## ii. Key results

- `Channel.starAlgEquivOfInverse` : the ⋆-isomorphism of a completely positive channel with a
  completely positive inverse.
- `Channel.completelyPositiveReversibleEquiv` : reversible transformations that are completely
  positive in both directions are the ⋆-isomorphisms.
- `Channel.completelyPositiveUnitsEquiv` : the invertible completely positive channels of a system
  are its ⋆-automorphisms.
- `Channel.ofUnitary` : the reversible transformation `A ↦ U⋆ A U` of a unitary `U`.

## iii. Table of contents

- A. Undoing a channel on all operators
- B. Channels with completely positive inverses
- C. Reversible transformations and ⋆-isomorphisms
- D. Unitary transformations

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory

namespace Channel

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [CStarAlgebra ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  {Φ : Channel (ofCStarAlgebra 𝒜) (ofCStarAlgebra ℬ)}
  {Ψ : Channel (ofCStarAlgebra ℬ) (ofCStarAlgebra 𝒜)}

/-! ## A. Undoing a channel on all operators -/

/-- If `Ψ` undoes `Φ` on observables then their extensions cancel on all operators. -/
lemma extend_leftInverse_apply (h : Ψ.comp Φ = id _) (a : 𝒜) :
    Ψ.extend (Φ.extend a) = a := by
  simpa [extend_comp] using DFunLike.congr_fun (congrArg Channel.extend h) a

/-! ## B. Channels with completely positive inverses -/

/-- The Kadison–Schwarz inequalities for a channel and its inverse give equality on `a⋆ a`. -/
lemma extend_star_mul_self_of_inverse
    (hΦ : Φ.IsCompletelyPositive) (hΨ : Ψ.IsCompletelyPositive)
    (h₁ : Ψ.comp Φ = id _) (h₂ : Φ.comp Ψ = id _) (a : 𝒜) :
    Φ.extend (star a * a) = star (Φ.extend a) * Φ.extend a := by
  apply Function.LeftInverse.injective (extend_leftInverse_apply h₂)
  rw [extend_leftInverse_apply h₁]
  refine le_antisymm ?_ ?_
  · simpa only [extend_leftInverse_apply h₁] using hΨ.kadison_schwarz (Φ.extend a)
  · simpa only [extend_leftInverse_apply h₁] using
      OrderHomClass.mono Ψ.extend (hΦ.kadison_schwarz a)

/-- The ⋆-isomorphism of a completely positive channel with a completely positive inverse. -/
noncomputable def starAlgEquivOfInverse (hΦ : Φ.IsCompletelyPositive)
    (hΨ : Ψ.IsCompletelyPositive) (h₁ : Ψ.comp Φ = id _) (h₂ : Φ.comp Ψ = id _) :
    𝒜 ≃⋆ₐ[ℂ] ℬ where
  toFun := Φ.extend
  invFun := Ψ.extend
  left_inv := extend_leftInverse_apply h₁
  right_inv := extend_leftInverse_apply h₂
  map_add' := map_add Φ.extend
  map_smul' := map_smul Φ.extend
  map_star' := map_star Φ.extend
  map_mul' := Φ.extend.apply_mul_of_apply_star_mul_self
    (extend_star_mul_self_of_inverse hΦ hΨ h₁ h₂)

/-- The ⋆-isomorphism of a channel with a completely positive inverse is its extension. -/
@[simp]
lemma starAlgEquivOfInverse_apply (hΦ : Φ.IsCompletelyPositive) (hΨ : Ψ.IsCompletelyPositive)
    (h₁ : Ψ.comp Φ = id _) (h₂ : Φ.comp Ψ = id _) (a : 𝒜) :
    starAlgEquivOfInverse hΦ hΨ h₁ h₂ a = Φ.extend a := rfl

/-! ## C. Reversible transformations and ⋆-isomorphisms -/

/-- The channel of the inverse of a ⋆-isomorphism undoes the channel of the ⋆-isomorphism. -/
lemma leftInverse_ofStarAlgHom_symm (E : 𝒜 ≃⋆ₐ[ℂ] ℬ) :
    Function.LeftInverse (ofStarAlgHom E.symm.toStarAlgHom) (ofStarAlgHom E.toStarAlgHom) := by
  intro A
  exact Subtype.ext (E.symm_apply_apply A)

/-- A ⋆-isomorphism as a reversible transformation of observables. -/
noncomputable def reversibleOfStarAlgEquiv (E : 𝒜 ≃⋆ₐ[ℂ] ℬ) :
    Reversible (ofCStarAlgebra 𝒜) (ofCStarAlgebra ℬ) :=
  Reversible.ofChannels (ofStarAlgHom E.toStarAlgHom) (ofStarAlgHom E.symm.toStarAlgHom)
    (leftInverse_ofStarAlgHom_symm E) (leftInverse_ofStarAlgHom_symm E.symm)

/-- Reversible transformations that are completely positive in both directions are the
⋆-isomorphisms. -/
noncomputable def completelyPositiveReversibleEquiv :
    {e : Reversible (ofCStarAlgebra 𝒜) (ofCStarAlgebra ℬ) //
      e.toChannel.IsCompletelyPositive ∧ e.symm.toChannel.IsCompletelyPositive} ≃
      (𝒜 ≃⋆ₐ[ℂ] ℬ) where
  toFun e := starAlgEquivOfInverse e.2.1 e.2.2 (Channel.ext e.1.symm_apply_apply)
    (Channel.ext e.1.apply_symm_apply)
  invFun E := ⟨reversibleOfStarAlgEquiv E, isCompletelyPositive_ofStarAlgHom _,
    isCompletelyPositive_ofStarAlgHom _⟩
  left_inv e := Subtype.ext (Reversible.ext (DFunLike.congr_fun (ofComplex_extend e.1.toChannel) :))
  right_inv E := StarAlgEquiv.ext (extend_ofStarAlgHom_apply E.toStarAlgHom)

/-- The invertible completely positive channels of a system are its ⋆-automorphisms. -/
noncomputable def completelyPositiveUnitsEquiv :
    (completelyPositive (𝒜 := 𝒜))ˣ ≃* (𝒜 ≃⋆ₐ[ℂ] 𝒜) where
  toFun u := starAlgEquivOfInverse u.1.2 u⁻¹.1.2 (congrArg Subtype.val u.inv_mul)
    (congrArg Subtype.val u.mul_inv)
  invFun E := ⟨⟨ofStarAlgHom E.toStarAlgHom, isCompletelyPositive_ofStarAlgHom _⟩,
    ⟨ofStarAlgHom E.symm.toStarAlgHom, isCompletelyPositive_ofStarAlgHom _⟩,
    Subtype.ext (Channel.ext (leftInverse_ofStarAlgHom_symm E.symm)),
    Subtype.ext (Channel.ext (leftInverse_ofStarAlgHom_symm E))⟩
  left_inv u := Units.ext (Subtype.ext (ofComplex_extend u.1.1))
  right_inv E := StarAlgEquiv.ext (extend_ofStarAlgHom_apply E.toStarAlgHom)
  map_mul' u v := StarAlgEquiv.ext (DFunLike.congr_fun (extend_comp u.1.1 v.1.1) :)

/-! ## D. Unitary transformations -/

/-- The reversible transformation `A ↦ U⋆ A U` of a unitary `U`. -/
noncomputable def ofUnitary (U : unitary 𝒜) : Reversible (ofCStarAlgebra 𝒜) (ofCStarAlgebra 𝒜) :=
  reversibleOfStarAlgEquiv (Unitary.conjStarAlgAut ℂ 𝒜 (star U))

@[simp]
lemma coe_ofUnitary (U : unitary 𝒜) (A : (ofCStarAlgebra 𝒜).Observables) :
    (ofUnitary U A : 𝒜) = star (U : 𝒜) * A * U := by
  change Unitary.conjStarAlgAut ℂ 𝒜 (star U) (A : 𝒜) = _
  simp [Unitary.conjStarAlgAut_apply]

/-- Unitary transformations are completely positive in both directions. -/
lemma isCompletelyPositive_ofUnitary (U : unitary 𝒜) :
    (ofUnitary U).toChannel.IsCompletelyPositive ∧
      (ofUnitary U).symm.toChannel.IsCompletelyPositive :=
  (completelyPositiveReversibleEquiv.symm (Unitary.conjStarAlgAut ℂ 𝒜 (star U))).2

/-- The inverse of `A ↦ U⋆ A U` is `A ↦ U A U⋆`. -/
@[simp]
lemma coe_ofUnitary_symm (U : unitary 𝒜) (A : (ofCStarAlgebra 𝒜).Observables) :
    ((ofUnitary U).symm A : 𝒜) = U * A * star (U : 𝒜) := by
  change (Unitary.conjStarAlgAut ℂ 𝒜 (star U)).symm (A : 𝒜) = _
  simp

end Channel
