/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.ApproxObservables
public import Physlib.ProbabilisticTheory.Classical.Effect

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

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {Q : ProbabilisticTheory}

/-! ## A. Normal channels are determined by events -/

/-- Channels that agree on the indicators of events agree on observables with finitely many
values, which are finite combinations of indicators. -/
lemma apply_ofSimpleFunc_eq {φ ψ : Channel (measurable X) Q}
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s)) (g : SimpleFunc X ℝ) :
    φ (ofSimpleFunc g) = ψ (ofSimpleFunc g) := by
  have hg : ofSimpleFunc g = ∑ y ∈ g.range,
      y • (indicator ⟨g ⁻¹' {y}, g.measurableSet_preimage _⟩ : Observables (measurable X)) := by
    apply DFunLike.ext
    intro x
    simp only [sum_apply, smul_apply, coe_indicator, coe_ofSimpleFunc]
    exact (g.sum_range_mul_indicator x).symm
  simp [hg, h]

/-- Normal channels that agree on the indicators of all events are equal. -/
lemma ext_of_isNormal {φ ψ : Channel (measurable X) Q} (hφ : φ.IsNormal) (hψ : ψ.IsNormal)
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s)) : φ = ψ := by
  ext f
  refine (hφ _ _ (monotone_approxObservables f) (isLUB_approxObservables f)).unique ?_
  simpa only [Function.comp_def, approxObservables, apply_ofSimpleFunc_eq h] using
    hψ _ _ (monotone_approxObservables f) (isLUB_approxObservables f)

end ProbabilisticTheory.Classical
