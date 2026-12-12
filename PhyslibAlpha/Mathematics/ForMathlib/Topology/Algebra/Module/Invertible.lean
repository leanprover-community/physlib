/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!

# Invertibility of continuous linear maps: persistence, products, and completeness

## i. Overview

The totalized inverse of a continuous linear map is zero when the map is not invertible.
Consequently, convergence of inverse maps to any nonzero map forces eventual invertibility.
The inverse of an invertible map also suffices, including on trivial spaces. These results apply
without completeness or continuity of the original family, and are useful when differentiating
inverse families. The difference of two inverses satisfies the resolvent identity, which
controls variation of inverse operators by variation of the original operators.

## ii. Key results

TODO

## iii. Table of contents

- A. Invertibility of continuous linear maps: persistence, products, and completeness

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible`).

-/

public section

open Filter
open scoped Topology

namespace ContinuousLinearMap

section IsUnit

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

end IsUnit

section Sub

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [IsTopologicalAddGroup F]

end Sub

section CompleteSpace

variable {R E F : Type*} [Semiring R]
  [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] [Module R E]
  [UniformSpace F] [AddCommGroup F] [IsUniformAddGroup F] [Module R F]

end CompleteSpace

variable {𝕜 E F ι : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F]

section Smul

variable {𝕜 M M₂ : Type*} [Semifield 𝕜]
  [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M] [ContinuousConstSMul 𝕜 M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module 𝕜 M₂] [ContinuousConstSMul 𝕜 M₂]

end Smul

section SMulId

variable {R S M : Type*} [Semiring R] [GroupWithZero S] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [DistribMulAction S M] [SMulCommClass R S M] [ContinuousConstSMul S M]

end SMulId

section ProdMap

variable {R M₁ M₂ M₃ M₄ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]
  [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R M₄]

end ProdMap

section FstPreserving

variable {R M₁ M₂ M₃ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommGroup M₃] [Module R M₃] [IsTopologicalAddGroup M₃]

/-- A continuous linear map `T : M₁ × M₂ → M₁ × M₃` which preserves the first coordinate is block
lower triangular, `T (a, b) = (a, C a + K b)`, so it is invertible exactly when its diagonal block
`K = snd ∘ T ∘ inr : M₂ → M₃` is. -/

theorem isInvertible_iff_of_fst_comp_eq {T : M₁ × M₂ →L[R] M₁ × M₃}
    (hT : fst R M₁ M₃ ∘L T = fst R M₁ M₂) :
    T.IsInvertible ↔ (snd R M₁ M₃ ∘L T ∘L inr R M₁ M₂).IsInvertible := by
  have hfst (p : M₁ × M₂) : (T p).1 = p.1 := DFunLike.congr_fun hT p
  constructor
  · intro h
    -- The inverse of `T` also preserves the first coordinate, so its diagonal block inverts that
    -- of `T`.
    have hinv (q : M₁ × M₃) : (T.inverse q).1 = q.1 := by
      rw [← hfst, h.self_apply_inverse]
    refine IsInvertible.of_inverse (g := snd R M₁ M₂ ∘L T.inverse ∘L inr R M₁ M₃) ?_ ?_
    · ext c
      have hq : T.inverse (0, c) = (0, (T.inverse (0, c)).2) := Prod.ext (hinv _) rfl
      have := congrArg Prod.snd (h.self_apply_inverse (0, c))
      rw [hq] at this
      simpa using this
    · ext b
      have hq : T (0, b) = (0, (T (0, b)).2) := Prod.ext (hfst _) rfl
      have := congrArg Prod.snd (h.inverse_apply_self (0, b))
      rw [hq] at this
      simpa using this
  · rintro ⟨K, hK⟩
    refine ⟨(ContinuousLinearEquiv.refl R M₁).skewProd K (snd R M₁ M₃ ∘L T ∘L inl R M₁ M₂), ?_⟩
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · simp [hfst]
    · have hp : p = (p.1, 0) + (0, p.2) := by simp
      have hKp : K p.2 = (T (0, p.2)).2 := DFunLike.congr_fun hK p.2
      conv_rhs => rw [hp, map_add]
      simp [hKp, add_comm]

end FstPreserving

section OneSubComp

variable {R M N : Type*} [Ring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]

end OneSubComp

end ContinuousLinearMap
