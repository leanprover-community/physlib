/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Effect
public import Physlib.ProbabilisticTheory.Classical.DiscreteObservables

/-!
# Channels of classical systems

A channel from a classical system is determined by the indicators of events.

## i. Overview

The sharp effects of a classical system are its events and they determine every channel.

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
  refine Channel.ext_of_isSharp dense_span_sharp fun e he ↦ ?_
  obtain ⟨s, hs⟩ := sharpEffectOrderIso.surjective ⟨e, he⟩
  obtain rfl : indicator s = e := congrArg Subtype.val hs
  exact h s

end ProbabilisticTheory.Classical
