/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.VectorState

/-!
# Observables of a quantum system

The order of the bounded observables of a quantum system.

## i. Overview

The bounded observables of a quantum system are the self-adjoint bounded operators on its Hilbert
space `H`. An observable `A` is smaller than an observable `B` when `B - A` is positive.

The vector states decide this order. An observable is positive exactly when its expectation value
`⟪v, A v⟫ / ‖v‖²` is positive for every nonzero vector `v`. So observables are ordered exactly as
their expectation values in the vector states.

## ii. Key results

- `QuantumMechanics.le_iff_forall_vectorState_le` : observables are ordered exactly as their
  expectation values in the vector states.
- `QuantumMechanics.vectorStateOrderEmbedding` : the map sending an observable to its expectation
  values in the vector states preserves and reflects the order.

## iii. Table of contents

- A. The order of the observables

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap Projectivization
open scoped ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The order of the observables -/

/-- An observable is positive exactly when its expectation values in the vector states are
positive. -/
lemma nonneg_iff_forall_vectorState_nonneg {A : (quantum H).Observables} :
    0 ≤ A ↔ ∀ p, 0 ≤ vectorState p A := by
  refine ⟨fun h p ↦ map_nonneg (vectorState p) h, fun h ↦ Subtype.coe_le_coe.mp ?_⟩
  refine nonneg_iff_isPositive.mpr ⟨A.2.isSymmetric, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, reApplyInnerSelf_apply]
  have hp := mul_nonneg (h (mk ℂ x hx)) (sq_nonneg ‖x‖)
  rw [vectorState_mk_apply, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))] at hp
  rwa [reApplyInnerSelf_apply, inner_re_symm]

/-- Observables are ordered exactly as their expectation values in the vector states. -/
lemma le_iff_forall_vectorState_le {A B : (quantum H).Observables} :
    A ≤ B ↔ ∀ p, vectorState p A ≤ vectorState p B := by
  rw [← sub_nonneg, nonneg_iff_forall_vectorState_nonneg]
  simp

/-- The map sending an observable to its expectation values in the vector states. Observables
are ordered exactly as these expectation values. -/
noncomputable def vectorStateOrderEmbedding : (quantum H).Observables ↪o (ℙ ℂ H → ℝ) :=
  .ofMapLEIff (fun A p ↦ vectorState p A) fun _ _ ↦ le_iff_forall_vectorState_le.symm

@[simp]
lemma vectorStateOrderEmbedding_apply (A : (quantum H).Observables) (p : ℙ ℂ H) :
    vectorStateOrderEmbedding A p = vectorState p A := rfl

end QuantumMechanics
