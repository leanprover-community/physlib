/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Composite.Product

/-!
# Uncorrelated systems

Two systems are uncorrelated when expectation values of products are products of expectation
values.

## i. Overview

Two coins that always agree are correlated although each of them alone is a fair coin. The
marginals of a state do not show such correlations. In an uncorrelated state the two systems have
nothing to do with each other and the marginals determine the expectation value of every product
`a ⊗ b`.

## ii. Key results

- `ProbabilisticTheory.Composite.IsUncorrelated` : the two systems are uncorrelated in a state.
- `ProbabilisticTheory.Composite.isUncorrelated_iff_exists_isProduct` : the uncorrelated
  states are the product states.

## iii. Table of contents

- A. Uncorrelated states
- B. Uncorrelated states are product states

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Composite

variable {P Q R : ProbabilisticTheory}

/-! ## A. Uncorrelated states -/

/-- Two systems are uncorrelated in the state `ω` when `ω (a ⊗ b) = ω (a ⊗ 1) * ω (1 ⊗ b)` for all
observables `a` and `b`. -/
def IsUncorrelated (C : Composite P Q R) (ω : R.State) : Prop :=
  ∀ a b, ω (C.prod a b) = C.marginalLeft ω a * C.marginalRight ω b

/-- Being uncorrelated does not depend on the order of the two systems. -/
lemma IsUncorrelated.swap {C : Composite P Q R} {ω : R.State} (h : C.IsUncorrelated ω) :
    C.swap.IsUncorrelated ω :=
  fun b a ↦ (h a b).trans (mul_comm _ _)

/-! ## B. Uncorrelated states are product states -/

/-- A state is uncorrelated exactly when it is a product state. -/
lemma isUncorrelated_iff_exists_isProduct (C : Composite P Q R) {ω : R.State} :
    C.IsUncorrelated ω ↔ ∃ α β, C.IsProduct ω α β := by
  refine ⟨fun h ↦ ⟨_, _, h⟩, ?_⟩
  rintro ⟨α, β, h⟩ a b
  rw [h.marginalLeft_eq, h.marginalRight_eq, h]

end ProbabilisticTheory.Composite
