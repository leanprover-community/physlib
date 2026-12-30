/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Convex

/-!
# States

## i. Overview

A state assigns each observable its expectation value. It is a channel into the real numbers:
positive (`0 ≤ A ⟹ 0 ≤ ω A`) and normalized so the certain outcome reads `ω 1 = 1`. In quantum
mechanics, `ω A = tr(ρA)` for a density matrix `ρ`.

A state is pure when it is no genuine mixture of two other states.

## ii. Key results

- `ProbabilisticTheory.State` : normalized real expectation functionals on observables.
- `ProbabilisticTheory.State.comap` : pull back a state by evaluating observables through a
  channel.
- `ProbabilisticTheory.State.IsPure` : a state which is no genuine mixture of two other states.

## iii. Table of contents

- A. States
- B. Transporting states along channels
- C. Pure states

## iv. References

-/

@[expose] public section

/-!

## A. States

-/

/-- States assign normalized real expectation values to observables. -/
abbrev ProbabilisticTheory.State (P : ProbabilisticTheory) := Channel P .real

namespace ProbabilisticTheory.State

variable {P Q : ProbabilisticTheory}

instance : FunLike P.State P.Observables ℝ :=
  inferInstanceAs (FunLike (Channel P .real) P.Observables ℝ)

/-- The real positive functional underlying a state. -/
abbrev toPositiveLinearMap (ω : P.State) : P.Observables →ₚ[ℝ] ℝ :=
  Channel.toPositiveLinearMap ω

/-- The real linear functional underlying a state. -/
abbrev toLinearMap (ω : P.State) : P.Observables →ₗ[ℝ] ℝ :=
  ω.toPositiveLinearMap.toLinearMap

@[simp]
lemma toPositiveLinearMap_apply (ω : P.State) (A : P.Observables) :
    ω.toPositiveLinearMap A = ω A := rfl

/-!

## B. Transporting states along channels

-/

/-- A channel `Φ` evolves an observable `A` to `Φ A` in the Heisenberg picture and a state `ω` to
`ω ∘ Φ` in the Schrödinger picture. Both give the expectation value `ω (Φ A)`. -/
def comap (ω : Q.State) (f : Channel P Q) : P.State := ω.comp f

@[simp]
lemma comap_apply (ω : Q.State) (f : Channel P Q) (x : P.Observables) :
    ω.comap f x = ω (f x) := rfl

/-- A state that evolves by `Φ` and then by `Ψ` evolves by the channel `A ↦ Φ (Ψ A)`. The
observables evolve in the reversed order. -/
lemma comap_comap {R : ProbabilisticTheory} (ω : R.State) (Φ : Channel Q R) (Ψ : Channel P Q) :
    (ω.comap Φ).comap Ψ = ω.comap (Φ.comp Ψ) := rfl

/-!

## C. Pure states

-/

/-- A state is pure when it is no genuine mixture of two other states. -/
abbrev IsPure (ω : P.State) : Prop := Channel.IsExtreme ω

end ProbabilisticTheory.State
