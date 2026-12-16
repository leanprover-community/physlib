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

Every positive observable is the supremum of an increasing sequence of finite combinations of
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

/-- Channels that agree on the indicators of events agree on the approximations of an
observable, which are finite combinations of indicators. -/
lemma apply_approxObservables_eq {φ ψ : Channel (measurable X) Q}
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s))
    (f : Observables (measurable X)) (n : ℕ) :
    φ (approxObservables f n) = ψ (approxObservables f n) := by
  set g := SimpleFunc.realApprox f n
  have hg : approxObservables f n = ∑ y ∈ g.range,
      y • (indicator ⟨g ⁻¹' {y}, g.measurableSet_preimage _⟩ : Observables (measurable X)) := by
    apply DFunLike.ext
    intro x
    simp only [sum_apply, smul_apply, coe_indicator]
    exact (g.sum_range_mul_indicator x).symm
  simp [hg, h]

/-- Normal channels that agree on the indicators of all events are equal. -/
lemma ext_of_isNormal {φ ψ : Channel (measurable X) Q} (hφ : φ.IsNormal) (hψ : ψ.IsNormal)
    (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s)) : φ = ψ := by
  have hpos (f : Observables (measurable X)) (hf : 0 ≤ f) : φ f = ψ f :=
    (hφ _ _ (monotone_approxObservables f) (isLUB_approxObservables hf)).unique <| by
      simpa only [Function.comp_def, apply_approxObservables_eq h] using
        hψ _ _ (monotone_approxObservables f) (isLUB_approxObservables hf)
  ext f
  obtain ⟨p, q, rfl⟩ := PosCone.exists_sub f
  rw [map_sub, map_sub, hpos p p.2, hpos q q.2]

end ProbabilisticTheory.Classical
