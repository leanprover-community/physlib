/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.ApproxObservables

/-!
# Channels of classical systems

A normal channel from a classical system is determined by the indicators of events.

## i. Overview

Every observable is the supremum of an increasing sequence of finite combinations of
indicators. A normal channel preserves this supremum, so it is determined by the indicators.

## ii. Key results

- `ProbabilisticTheory.Classical.ext_of_isNormal` : normal channels that agree on the indicators of
  events are equal.

## iii. Table of contents

- A. Normal channels are determined by events

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

variable {X : Type*} [MeasurableSpace X] {Q : ProbabilisticTheory}

/-! ## A. Normal channels are determined by events -/

/-- Normal channels that agree on the indicators of all events are equal. -/
lemma ext_of_isNormal {φ ψ : Channel (measurable X) Q} (hφ : φ.IsNormal) (hψ : ψ.IsNormal)
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s)) : φ = ψ := by
  ext f
  refine (hφ _ _ (monotone_approxObservables f) (isLUB_approxObservables f)).unique ?_
  simpa only [Function.comp_def, approxObservables,
    apply_observablesOfSimpleFunc_eq_of_indicator h] using
    hψ _ _ (monotone_approxObservables f) (isLUB_approxObservables f)

end ProbabilisticTheory.Classical
