/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Effect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Physlib.ProbabilisticTheory.Classical.Effect

/-!
# Measurements

A measurement turns states into probability distributions of outcomes.

## i. Overview

A measurement with outcomes in `X` is a normal channel from the classical system on `X`. The
effect of an event `s` is the observable whose expectation value in a state is the probability
that the outcome lies in `s`. A measurement is projective when its effects are sharp.

## ii. Key results

- `ProbabilisticTheory.Measurement` : measurements with outcomes in `X`.
- `ProbabilisticTheory.Measurement.effect` : the effect of an event.
- `ProbabilisticTheory.Measurement.IsProjective` : projective measurements.
- `ProbabilisticTheory.Measurement.map` : measuring after a channel.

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

/-- A measurement with outcomes in `X` is a normal channel from the classical system on `X`. -/
structure Measurement extends Channel (measurable X) P where
  /-- Probabilities of countably many disjoint events add up. -/
  isNormal : toChannel.IsNormal

namespace Measurement

variable {P X} {Q : ProbabilisticTheory} (M : P.Measurement X)

/-- A measurement is determined by its channel. -/
lemma toChannel_injective : Injective (toChannel : P.Measurement X → _) := by
  rintro ⟨Φ, _⟩ ⟨Ψ, _⟩ rfl
  rfl

/-! ## B. The effect of an event -/

/-- The effect of an event `s` is the observable whose expectation value in a state is the
probability that the outcome lies in `s`. -/
noncomputable def effect (s : Event X) : P.Effect :=
  M.toChannel.mapEffect (indicator s)

@[simp]
lemma coe_effect (s : Event X) : (M.effect s : P.Observables) = M.toChannel (indicator s) := rfl

/-- A measurement is projective when all its effects are sharp. -/
def IsProjective : Prop := ∀ s, Effect.IsSharp (M.effect s)

/-! ## C. Measuring after a channel -/

/-- Measuring `M` after the normal channel `φ`. -/
noncomputable def map (φ : Channel P Q) (hφ : φ.IsNormal) : Q.Measurement X where
  toChannel := φ.comp M.toChannel
  isNormal := M.isNormal.comp hφ

lemma coe_effect_map (φ : Channel P Q) (hφ : φ.IsNormal) (s : Event X) :
    ((M.map φ hφ).effect s : Q.Observables) = φ (M.effect s) := rfl

end Measurement

end ProbabilisticTheory
