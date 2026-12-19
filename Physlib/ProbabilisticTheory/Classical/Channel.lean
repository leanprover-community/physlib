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
A channel is normal as soon as the effects of increasing events increase to the effect of their
union, which says that the probabilities of countably many disjoint events add up.

## ii. Key results

- `ProbabilisticTheory.Classical.ext_of_isNormal` : normal channels that agree on the indicators of
  events are equal.
- `ProbabilisticTheory.Classical.isNormal_of_isLUB_indicator` : normality only has to be checked
  for events.

## iii. Table of contents

- A. Normal channels are determined by events
- B. Normality from events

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

/-! ## B. Normality from events -/

/-- A channel from a classical system is normal if the effects of increasing events increase to the
effect of their union. -/
lemma isNormal_of_isLUB_indicator {φ : Channel (measurable X) Q}
    (h : ∀ s : ℕ → Event X, Monotone s →
      IsLUB (Set.range fun n ↦ φ (indicator (s n))) (φ (indicator (Event.iUnion s)))) :
    φ.IsNormal := by
  intro f g hf hg
  refine ⟨Set.forall_mem_range.mpr ?_, ?_⟩
  · intro n
    exact OrderHomClass.mono φ (hg.1 (Set.mem_range_self n))
  intro b hb
  refine sub_nonpos.mp (le_zero_of_forall_pos_smul_one_le _ ?_)
  intro ε hε
  obtain ⟨s, K, hs, hU, hK, hle⟩ := exists_event_sub_le hf hg hε
  have hφ (n : ℕ) : K • φ (indicator (s n)) ≤ b + ε • 1 + K • 1 - φ g := by
    have hm := OrderHomClass.mono φ (hle n)
    simp only [map_add, map_sub, map_smul, map_one] at hm
    refine sub_nonneg.mp ((add_nonneg (sub_nonneg.mpr hm)
      (sub_nonneg.mpr (hb (Set.mem_range_self n)))).trans_eq ?_)
    simp only [Function.comp_apply]
    module
  have h₁ := (h s hs).2 (Set.forall_mem_range.mpr
    (by intro n; exact (le_inv_smul_iff_of_pos hK).mpr (hφ n)))
  rw [hU, indicator_top, Effect.coe_one, map_one, le_inv_smul_iff_of_pos hK, ← sub_nonneg] at h₁
  refine sub_nonneg.mp (h₁.trans_eq ?_)
  module

end ProbabilisticTheory.Classical
