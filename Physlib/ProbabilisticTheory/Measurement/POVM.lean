/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Basic
public import Physlib.ProbabilisticTheory.Classical.Channel

/-!
# Positive operator-valued measures

The effects of a measurement form a POVM, which determines the measurement.

## i. Overview

A POVM assigns an effect to every event. The certain event has the unit effect and the effects of
countably many disjoint events add up. A PVM is a POVM with sharp effects, such as the spectral
projections of an observable.

## ii. Key results

- `ProbabilisticTheory.POVM` : positive operator-valued measures.
- `ProbabilisticTheory.PVM` : projection-valued measures.
- `ProbabilisticTheory.Measurement.povm` : the POVM of a measurement.
- `ProbabilisticTheory.Measurement.povm_injective` : a measurement is determined by its POVM.

## iii. Table of contents

- A. Positive operator-valued measures
- B. The POVM of a measurement

## iv. References

* None.

-/

@[expose] public section

open Function ProbabilisticTheory.Classical

namespace ProbabilisticTheory

variable (P : ProbabilisticTheory) (X : Type*) [MeasurableSpace X]

/-! ## A. Positive operator-valued measures -/

/-- A positive operator-valued measure assigns an effect to every event. -/
@[ext]
structure POVM where
  /-- The effect of an event. -/
  effect : Event X → P.Effect
  /-- The certain event has the unit effect. -/
  effect_top : effect ⊤ = 1
  /-- Effects of disjoint events add up. -/
  effect_union {s t : Event X} (h : Disjoint (s : Set X) t) :
    (effect (s ∪ t) : P.Observables) = effect s + effect t
  /-- Effects of countably many disjoint events add up to the effect of their union. -/
  isLUB_sum_effect {s : ℕ → Event X} (hs : Pairwise (Disjoint on fun n ↦ (s n : Set X))) :
    IsLUB (Set.range fun N ↦ ∑ n ∈ Finset.range N, (effect (s n) : P.Observables))
      (effect (Event.iUnion s))

/-- The impossible event has the zero effect. -/
@[simp]
lemma POVM.effect_bot {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (E : P.POVM X) :
    (E.effect ⊥ : P.Observables) = 0 := by
  have h := E.effect_union (s := ⊥) (t := ⊥) (by simp)
  rwa [show (⊥ ∪ ⊥ : Event X) = ⊥ from sup_idem _, left_eq_add] at h

/-- A projection-valued measure is a POVM with sharp effects. -/
@[ext]
structure PVM extends P.POVM X where
  /-- Every event has a sharp effect. -/
  isSharp (s : Event X) : Effect.IsSharp (effect s)

/-! ## B. The POVM of a measurement -/

namespace Measurement

variable {P X} (M : P.Measurement X)

/-- The POVM of a measurement. -/
noncomputable def povm : P.POVM X where
  effect := M.effect
  effect_top := Subtype.ext (by simp)
  effect_union h := by simp [indicator_union h]
  isLUB_sum_effect hs := by
    simpa [Function.comp_def] using M.isNormal _ _
      ((Finset.sum_mono_set_of_nonneg fun n ↦ (indicator _).2.1).comp Finset.range_mono)
      (isLUB_sum_indicator hs)

/-- A measurement is determined by its POVM. -/
lemma povm_injective : Injective (povm : P.Measurement X → P.POVM X) := by
  intro M N h
  apply toChannel_injective
  apply ext_of_isNormal M.isNormal N.isNormal
  intro s
  exact congrArg Subtype.val (congrFun (congrArg POVM.effect h) s)

/-- The PVM of a projective measurement. -/
noncomputable def pvm (hM : M.IsProjective) : P.PVM X := ⟨M.povm, hM⟩

end Measurement

end ProbabilisticTheory
