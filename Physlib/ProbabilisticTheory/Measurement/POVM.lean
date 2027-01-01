/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Effect.Complement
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
- `ProbabilisticTheory.POVM.isGLB_complement_effect` : if increasing events exhaust all outcomes,
  the complements of their effects decrease to zero.

## iii. Table of contents

- A. Positive operator-valued measures
- B. The POVM of a measurement
- C. Events that exhaust all outcomes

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
  /-- Effects of increasing events increase to the effect of their union. -/
  isLUB_effect_iUnion {s : ℕ → Event X} (hs : Monotone s) :
    IsLUB (Set.range (Subtype.val ∘ effect ∘ s)) (effect (Event.iUnion s))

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
  isLUB_effect_iUnion hs :=
    M.isNormal _ _ ((Subtype.val_monotone _).comp (monotone_indicator.comp hs))
      (isLUB_indicator_iUnion hs)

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

/-! ## C. Events that exhaust all outcomes -/

namespace POVM

variable {P X} (E : P.POVM X)

/-- If increasing events exhaust all outcomes, the complements of their effects decrease to
zero. -/
lemma isGLB_complement_effect {s : ℕ → Event X} (hs : Monotone s) (hU : Event.iUnion s = ⊤) :
    IsGLB (Set.range (Subtype.val ∘ Effect.complement ∘ E.effect ∘ s)) 0 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (Effect.complement (E.effect (s n))).2.1
  intro A hA
  have h : (E.effect (Event.iUnion s) : P.Observables) ≤ 1 - A := by
    refine (E.isLUB_effect_iUnion hs).2 ?_
    rintro _ ⟨n, rfl⟩
    exact le_sub_comm.mp (hA ⟨n, rfl⟩)
  rwa [hU, E.effect_top, Effect.coe_one, le_sub_self_iff] at h

end POVM

end ProbabilisticTheory
