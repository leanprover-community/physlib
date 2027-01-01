/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Composite.Marginal

/-!
# Product states

A product state describes two systems that are prepared independently of each other.

## i. Overview

Let one system be prepared in the state `α` and another system independently in the state `β`. The
expectation value of `a ⊗ b` is then the product `α a * β b`. Such a state of the composite system
is a product state and its marginals are `α` and `β`.

## ii. Key results

- `ProbabilisticTheory.Composite.IsProduct` : a state is the product of two states.
- `ProbabilisticTheory.Composite.IsProduct.marginalLeft_eq` : the left marginal of a product state.
- `ProbabilisticTheory.Composite.IsProduct.marginalRight_eq` : the right marginal of a product
  state.

## iii. Table of contents

- A. Product states
- B. Marginals of product states

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Composite

variable {P Q R : ProbabilisticTheory} {C : Composite P Q R} {ω : R.State} {α : P.State}
  {β : Q.State}

/-! ## A. Product states -/

/-- The state `ω` is the product of the states `α` and `β` when `ω (a ⊗ b) = α a * β b` for all
observables `a` and `b`. -/
def IsProduct (C : Composite P Q R) (ω : R.State) (α : P.State) (β : Q.State) : Prop :=
  ∀ a b, ω (C.prod a b) = α a * β b

/-! ## B. Marginals of product states -/

/-- The left marginal of the product of `α` and `β` is `α`. -/
lemma IsProduct.marginalLeft_eq (h : C.IsProduct ω α β) : C.marginalLeft ω = α := by
  ext a
  simp [h a 1]

/-- The right marginal of the product of `α` and `β` is `β`. -/
lemma IsProduct.marginalRight_eq (h : C.IsProduct ω α β) : C.marginalRight ω = β := by
  ext b
  simp [h 1 b]

end ProbabilisticTheory.Composite
