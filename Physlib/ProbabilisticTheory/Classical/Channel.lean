/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Norm
public import Physlib.ProbabilisticTheory.Classical.DiscreteObservables

/-!
# Channels of classical systems

A channel from a classical system is determined by the indicators of events.

## i. Overview

A channel is fixed on discrete observables by its values on events. Every observable is a limit of
discrete observables and channels are continuous, so events determine the whole channel.

## ii. Key results

- `ProbabilisticTheory.Classical.ext_of_indicator` : channels that agree on the indicators of events
  are equal.

## iii. Table of contents

- A. Channels are determined by events

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

variable {X : Type*} [MeasurableSpace X] {Q : ProbabilisticTheory}

/-! ## A. Channels are determined by events -/

/-- Channels that agree on the indicators of all events are equal. -/
lemma ext_of_indicator {φ ψ : Channel (measurable X) Q}
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s)) : φ = ψ := by
  refine DFunLike.coe_injective
    (denseRange_observablesOfSimpleFunc.equalizer φ.continuous ψ.continuous (funext fun g ↦ ?_))
  simp [observablesOfSimpleFunc_eq_sum_indicator, h]

end ProbabilisticTheory.Classical
