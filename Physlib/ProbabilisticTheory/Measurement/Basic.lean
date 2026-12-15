/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.NormalState
public import Physlib.ProbabilisticTheory.Channel.Effect

/-!
# Measurements

A measurement turns every state of a system into a probability distribution of outcomes.

## i. Overview

A measurement `M` with outcomes in `X` is described by what it does to functions of the outcome.
It sends a function `f` to the observable `M f` whose expectation value in every state is the
average of `f` over the outcomes. So a measurement is a channel from the classical system of its
outcomes. It is normal, so the probabilities of countably many disjoint events add up.

An event `s` has the effect `M 𝟙ₛ`. Its expectation value in a state is the probability that the
outcome lies in `s`. A measurement is projective when all its effects are sharp. In quantum
mechanics these are the measurements of an observable with the projections of its spectral
decomposition as effects.

Sending a system through a normal channel and then measuring it is again a measurement. Reading off
the configuration of a classical system is a measurement whose effects are the indicators of
events.

## ii. Key results

- `ProbabilisticTheory.Measurement` : measurements with outcomes in `X`.
- `ProbabilisticTheory.Measurement.effect` : the effect `M 𝟙ₛ` of an event `s`.
- `ProbabilisticTheory.Measurement.IsProjective` : measurements whose effects are all sharp.
- `ProbabilisticTheory.Measurement.map` : sending the system through a channel before measuring it.
- `ProbabilisticTheory.Measurement.outcome` : reading off the configuration of a classical system.

## iii. Table of contents

- A. Measurements
- B. The effect of an event
- C. Measuring after a channel

## iv. References

* None.

-/

@[expose] public section

open Function ProbabilisticTheory.Classical

namespace ProbabilisticTheory

variable (P : ProbabilisticTheory) (X : Type*) [MeasurableSpace X]

/-! ## A. Measurements -/

/-- A measurement with outcomes in `X` sends each function of the outcome to the observable with
the same expectation values. It is a normal channel from the classical system of outcomes. -/
structure Measurement extends Channel (measurable X) P where
  /-- The probabilities of countably many disjoint events add up. -/
  isNormal : toChannel.IsNormal

namespace Measurement

variable {P X} {Q : ProbabilisticTheory} (M : P.Measurement X)

/-- A measurement is determined by its channel. -/
lemma toChannel_injective : Injective (toChannel : P.Measurement X → _) := by
  rintro ⟨Φ, _⟩ ⟨Ψ, _⟩ rfl
  rfl

/-! ## B. The effect of an event -/

/-- The effect `M 𝟙ₛ` of an event `s`. Its expectation value in a state is the probability that
the outcome lies in `s`. -/
noncomputable def effect (s : Event X) : P.Effect :=
  M.toChannel.mapEffect (indicator s)

@[simp]
lemma coe_effect (s : Event X) : (M.effect s : P.Observables) = M.toChannel (indicator s) := rfl

/-- A measurement is projective when all its effects are sharp. -/
def IsProjective : Prop := ∀ s, Effect.IsSharp (M.effect s)

/-! ## C. Measuring after a channel -/

/-- Send the system through the normal channel `φ` and then measure it with `M`. -/
noncomputable def map (φ : Channel P Q) (hφ : φ.IsNormal) : Q.Measurement X where
  toChannel := φ.comp M.toChannel
  isNormal := M.isNormal.comp hφ

/-- The effects after the channel `φ` are `φ (M.effect s)`. -/
lemma coe_effect_map (φ : Channel P Q) (hφ : φ.IsNormal) (s : Event X) :
    ((M.map φ hφ).effect s : Q.Observables) = φ (M.effect s) := rfl

variable (X) in
/-- Reading off the configuration of a classical system. -/
noncomputable def outcome : (measurable X).Measurement X where
  toChannel := .id _
  isNormal _ _ _ h := h

/-- The effects of reading off the configuration are the indicators of events. -/
@[simp]
lemma effect_outcome (s : Event X) : (outcome X).effect s = indicator s := rfl

end Measurement

end ProbabilisticTheory
