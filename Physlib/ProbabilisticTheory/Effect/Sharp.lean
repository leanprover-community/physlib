/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Effect.Complement
public import Physlib.ProbabilisticTheory.OrderUnit.Archimedean
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.EReal.Inv

/-!
# Sharp effects

Sharp effects: extreme points of the effect interval, preserved by taking complements.

## i. Overview

The effect interval `[0, 1]` is convex. A sharp effect is an extreme point of it: one that cannot
be written as a nontrivial mixture of two distinct effects. Sharp effects generalize projections.

## ii. Key results

- `Effect.IsSharp` : an effect that cannot be written as a nontrivial mixture of two distinct
  effects.
- `Effect.isSharp_complement_iff` : sharpness is preserved by taking the complement.
- `HasDenseSharpEffects` : theories in which sharp effects span a dense subspace of the observables.

## iii. Table of contents

- A. Sharp effects
- B. Theories with enough sharp effects

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Effect

variable {P : ProbabilisticTheory}

/-!

## A. Sharp effects

-/

/-- An effect is sharp when it is an extreme point of the effect interval: it cannot be written as
a nontrivial mixture of two distinct effects. -/
def IsSharp (e : P.Effect) : Prop := (e : P.Observables) ∈ Set.extremePoints ℝ P.Effect

/-- The impossible outcome 0 is sharp. -/
lemma isSharp_zero : IsSharp (0 : P.Effect) := by
  refine ⟨(0 : P.Effect).2, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hz⟩ => ?_⟩
  have hax := (add_eq_zero_iff_of_nonneg (smul_nonneg ha.le hx₁.1)
    (smul_nonneg hb.le hx₂.1)).mp (by simpa using hz) |>.1
  exact (smul_eq_zero.mp hax).resolve_left ha.ne'

/-- Sharpness is preserved by taking the complement:
`e ↦ 1 - e` is an affine involution of the effect interval. -/
lemma isSharp_complement {e : P.Effect} (h : IsSharp e) : IsSharp (complement e) := by
  refine ⟨(complement e).2, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hz⟩ => ?_⟩
  rw [coe_complement] at hz ⊢
  have h₁ := (mem_extremePoints_iff_left.mp h).2 (1 - x₁) (complement ⟨x₁, hx₁⟩).2 (1 - x₂)
    (complement ⟨x₂, hx₂⟩).2
    ⟨a, b, ha, hb, hab, by linear_combination (norm := module) hab • (1 : P.Observables) - hz⟩
  rw [← h₁, sub_sub_cancel]

/-- Sharpness is preserved by taking the complement, in either direction. -/
lemma isSharp_complement_iff {e : P.Effect} : IsSharp (complement e) ↔ IsSharp e :=
  ⟨fun h => complement_complement e ▸ isSharp_complement h, isSharp_complement⟩

/-- The certain outcome 1 is sharp. -/
lemma isSharp_one : IsSharp (1 : P.Effect) :=
  complement_zero (P := P) ▸ isSharp_complement isSharp_zero

/-! ## B. Theories with enough sharp effects -/

/-- Every observable is a limit of linear combinations of sharp effects. -/
class _root_.ProbabilisticTheory.HasDenseSharpEffects (P : ProbabilisticTheory) : Prop where
  /-- The sharp effects span a dense subspace of the observables. -/
  dense_span : Dense (Submodule.span ℝ (Set.extremePoints ℝ P.Effect) : Set P.Observables)

end ProbabilisticTheory.Effect
