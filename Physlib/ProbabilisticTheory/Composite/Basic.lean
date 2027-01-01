/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Physlib.ProbabilisticTheory.Channel.Basic
public import Physlib.ProbabilisticTheory.OrderUnit.Basic
public import Physlib.ProbabilisticTheory.State.Basic

/-!
# Composite systems

Two systems described together by one theory.

## i. Overview

An observable `a` of one system and an observable `b` of another have a product `a ⊗ b` in the
composite system. Any state of one system can occur together with any state of the other. Classical
systems compose by the cartesian product of their configuration spaces and quantum systems by the
tensor product of their Hilbert spaces.

## ii. Key results

- `ProbabilisticTheory.Composite` : a theory that describes two systems together.
- `ProbabilisticTheory.Composite.swap` : the same composite system with the two systems exchanged.
- `ProbabilisticTheory.Composite.includeLeft` : the embedding `a ↦ a ⊗ 1` of the first system.
- `ProbabilisticTheory.Composite.includeRight` : the embedding `b ↦ 1 ⊗ b` of the second system.

## iii. Table of contents

- A. Composite systems
- B. Exchange of the two systems
- C. The embeddings of the two systems

## iv. References

* None.

-/

@[expose] public section

/-! ## A. Composite systems -/

/-- A way to regard the theory `R` as the composite of the systems `P` and `Q`. -/
structure ProbabilisticTheory.Composite (P Q R : ProbabilisticTheory) where
  /-- The product `a ⊗ b` of an observable `a` of the first system and an observable `b` of the
  second system. -/
  prod : P.Observables →ₗ[ℝ] Q.Observables →ₗ[ℝ] R.Observables
  /-- The product of two positive observables is positive. -/
  prod_nonneg : ∀ {a b}, 0 ≤ a → 0 ≤ b → 0 ≤ prod a b
  /-- The product of the two certain outcomes is the certain outcome. -/
  prod_one_one : prod 1 1 = 1
  /-- Any two states `α` and `β` of the two systems have a product state `ω`. -/
  exists_state : ∀ (α : P.State) (β : Q.State), ∃ ω : R.State, ∀ a b, ω (prod a b) = α a * β b

namespace ProbabilisticTheory.Composite

variable {P Q R : ProbabilisticTheory} (C : Composite P Q R)

attribute [simp] prod_one_one

/-! ## B. Exchange of the two systems -/

/-- The same composite system with the two systems exchanged. -/
def swap : Composite Q P R where
  prod := C.prod.flip
  prod_nonneg hb ha := C.prod_nonneg ha hb
  prod_one_one := C.prod_one_one
  exists_state β α := by
    obtain ⟨ω, h⟩ := C.exists_state α β
    exact ⟨ω, fun b a ↦ (h a b).trans (mul_comm _ _)⟩

@[simp]
lemma swap_prod (b : Q.Observables) (a : P.Observables) : C.swap.prod b a = C.prod a b := rfl

@[simp]
lemma swap_swap : C.swap.swap = C := rfl

/-! ## C. The embeddings of the two systems -/

/-- The embedding of the first system sends an observable `a` to `a ⊗ 1`. -/
def includeLeft : Channel P R :=
  .ofLinearMap (C.prod.flip 1) (fun _ ha ↦ C.prod_nonneg ha one_nonneg) C.prod_one_one

/-- The embedding of the second system sends an observable `b` to `1 ⊗ b`. -/
def includeRight : Channel Q R := C.swap.includeLeft

@[simp]
lemma includeLeft_apply (a : P.Observables) : C.includeLeft a = C.prod a 1 := rfl

@[simp]
lemma includeRight_apply (b : Q.Observables) : C.includeRight b = C.prod 1 b := rfl

end ProbabilisticTheory.Composite
