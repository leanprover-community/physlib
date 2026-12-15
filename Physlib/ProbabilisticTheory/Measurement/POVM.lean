/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Basic

/-!
# Positive operator-valued measures

The effects of a measurement form a positive operator-valued measure, which determines the
measurement.

## i. Overview

A positive operator-valued measure (POVM) `E` assigns an effect `E(s)` to every event `s`. The
certain event has the unit effect. The effects of disjoint events add up. The effects of an
increasing sequence of events increase to the effect of their union. In every normal state the
expectation values of the effects are then the probabilities of a distribution of outcomes. A
projection-valued measure (PVM) is a POVM whose effects are sharp, like the spectral projections
of a self-adjoint operator.

The effects of a measurement form a POVM. Two measurements with the same effects are equal,
because a normal channel from a classical system is determined by what it does to indicators.

## ii. Key results

- `ProbabilisticTheory.POVM` : positive operator-valued measures.
- `ProbabilisticTheory.PVM` : projection-valued measures.
- `ProbabilisticTheory.Measurement.povm` : the POVM of a measurement.
- `ProbabilisticTheory.Measurement.povm_injective` : a measurement is determined by its POVM.
- `ProbabilisticTheory.Measurement.pvm` : the PVM of a projective measurement.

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

/-- A positive operator-valued measure assigns an effect to every event. The certain event has the
unit effect. The effects of disjoint events add up. The effects of increasing events increase to
the effect of their union. -/
@[ext]
structure POVM where
  /-- The effect of an event. -/
  effect : Event X → P.Effect
  /-- The certain event has the unit effect. -/
  effect_top : effect ⊤ = 1
  /-- The effects of disjoint events add up. -/
  effect_union {s t : Event X} (h : Disjoint (s : Set X) t) :
    (effect (s ∪ t) : P.Observables) = effect s + effect t
  /-- The effects of increasing events increase to the effect of their union. -/
  isLUB_effect_iUnion {s : ℕ → Event X} (hs : Monotone s) :
    IsLUB (Set.range (Subtype.val ∘ effect ∘ s)) (effect (Event.iUnion s))

/-- A projection-valued measure is a positive operator-valued measure whose effects are sharp. -/
@[ext]
structure PVM extends P.POVM X where
  /-- Every event has a sharp effect. -/
  isSharp (s : Event X) : Effect.IsSharp (effect s)

/-! ## B. The POVM of a measurement -/

namespace Measurement

variable {P X} (M : P.Measurement X)

/-- The effects of a measurement form a positive operator-valued measure. -/
noncomputable def povm : P.POVM X where
  effect := M.effect
  effect_top := Subtype.ext (by simp)
  effect_union h := by simp [indicator_union h]
  isLUB_effect_iUnion hs := M.isNormal _ _ ((Subtype.mono_coe _).comp (monotone_indicator.comp hs))
    (isLUB_indicator_iUnion hs)

/-- A measurement is determined by its POVM. -/
lemma povm_injective : Injective (povm : P.Measurement X → P.POVM X) := fun M N h ↦
  toChannel_injective <| ext_of_isNormal M.isNormal N.isNormal fun s ↦
    congrArg Subtype.val (congrFun (congrArg POVM.effect h) s)

/-- The effects of a projective measurement form a projection-valued measure. -/
noncomputable def pvm (hM : M.IsProjective) : P.PVM X := ⟨M.povm, hM⟩

end Measurement

end ProbabilisticTheory
