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

A measurement is a normal channel from the classical system of its outcomes.

## i. Overview

A measurement with outcomes in `X` turns each state of a system into a distribution of outcomes.
Read on observables it is a channel from the classical system of bounded measurable functions on `X`
to the system. It sends a function of the outcome to the observable with the same expectation in
every state. It is normal so that the outcome statistics are countably additive.

The effect of an event is the image of its indicator. A measurement is projective when all its
effects are sharp. Measuring after a normal channel is again a measurement. Reading off the
configuration of a classical system is the identity channel.

## ii. Key results

- `ProbabilisticTheory.Measurement` : measurements with outcomes in a measurable space.
- `ProbabilisticTheory.Measurement.effect` : the effect of an event.
- `ProbabilisticTheory.Measurement.IsProjective` : projective measurements.
- `ProbabilisticTheory.Measurement.map` : measuring after a normal channel.
- `ProbabilisticTheory.Measurement.outcome` : measuring the configuration of a classical system.

## iii. Table of contents

- A. Measurements
- B. Effects of events
- C. Measuring after a channel

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory.Classical

namespace ProbabilisticTheory

variable (P : ProbabilisticTheory) (X : Type*) [MeasurableSpace X]

/-! ## A. Measurements -/

/-- A measurement with outcomes in `X` is a normal channel from the classical system of outcomes.
Physically it turns states of the system into distributions of outcomes. -/
structure Measurement extends Channel (measurable X) P where
  /-- The outcome statistics are countably additive. -/
  isNormal : toChannel.IsNormal

namespace Measurement

variable {P X} {Q : ProbabilisticTheory} (M : P.Measurement X)

/-! ## B. Effects of events -/

/-- The effect of an event is the image of its indicator. -/
noncomputable def effect (s : Event X) : P.Effect :=
  M.toChannel.mapEffect (indicator s)

@[simp]
lemma coe_effect (s : Event X) : (M.effect s : P.Observables) = M.toChannel (indicator s) := rfl

/-- A measurement is projective when its effects are sharp. -/
def IsProjective : Prop := ∀ s, Effect.IsSharp (M.effect s)

/-! ## C. Measuring after a channel -/

/-- Measuring `M` after the normal channel `φ`. -/
noncomputable def map (φ : Channel P Q) (hφ : φ.IsNormal) : Q.Measurement X where
  toChannel := φ.comp M.toChannel
  isNormal := M.isNormal.comp hφ

/-- Measuring after `φ` has the effects `φ (M.effect s)`. -/
lemma coe_effect_map (φ : Channel P Q) (hφ : φ.IsNormal) (s : Event X) :
    ((M.map φ hφ).effect s : Q.Observables) = φ (M.effect s) := rfl

variable (X) in
/-- Measuring the configuration of a classical system. -/
noncomputable def outcome : (measurable X).Measurement X where
  toChannel := .id _
  isNormal _ _ _ h := h

@[simp]
lemma effect_outcome (s : Event X) : (outcome X).effect s = indicator s := rfl

end Measurement

end ProbabilisticTheory
