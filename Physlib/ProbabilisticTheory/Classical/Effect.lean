/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Effect
public import Physlib.ProbabilisticTheory.Classical.Measurable
public import Mathlib.Order.Filter.IndicatorFunction

/-!
# Effects of classical theories

The indicator of an event is the effect with value `1` on the event and `0` outside.

## i. Overview

The effects of a classical theory are the observables with values between `0` and `1`. Each event
gives such an effect, its indicator. For a sequence of disjoint events the partial sums of the
indicators increase to the indicator of the union. Every indicator is a sharp effect.

The sharp effects are exactly the indicators. A sharp effect only takes the values `0` and `1`,
so it is the indicator of the event on which it is `1`.

## ii. Key results

- `ProbabilisticTheory.Classical.instFunLikeEffect` : the value of an effect in a configuration.
- `ProbabilisticTheory.Classical.indicator` : the indicator effect of an event.
- `ProbabilisticTheory.Classical.isLUB_sum_indicator` : the partial sums of the indicators of
  disjoint events increase to the indicator of their union.
- `ProbabilisticTheory.Classical.sharpEffectOrderIso` : the sharp effects are exactly the events.

## iii. Table of contents

- A. Values of effects
- B. Indicators of events
- C. Sharp effects are events

## iv. References

-/

@[expose] public section

open Set Function ProbabilisticTheory.Effect

namespace ProbabilisticTheory.Classical

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {S : StarSubalgebra ℂ (lp (fun _ : X ↦ ℂ) ∞)}
  [IsClosed (S : Set (lp (fun _ : X ↦ ℂ) ∞))]

/-! ## A. Values of effects -/

/-- The value of an effect in a configuration. -/
noncomputable instance instFunLikeEffect : FunLike (Effect (classical S)) X ℝ where
  coe e := (e : Observables (classical S))
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

omit [MeasurableSpace X] in
@[simp] lemma coe_effect (e : Effect (classical S)) : ⇑(e : Observables (classical S)) = e := rfl

/-! ## B. Indicators of events -/

/-- The indicator effect of an event `s`, with value `1` in `s` and `0` outside. -/
noncomputable def indicator (s : Event X) : Effect (measurable X) :=
  have h x : (s : Set X).indicator (1 : X → ℝ) x ∈ Icc 0 1 := by
    by_cases hx : x ∈ (s : Set X) <;> simp [hx]
  ⟨ofFun _ (measurable_one.indicator s.2) ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [(h x).1], (h x).2⟩⟩,
    mem_effect_iff.mpr h⟩

@[simp] lemma coe_indicator (s : Event X) :
    ⇑(indicator s : Observables (measurable X)) = (s : Set X).indicator 1 := rfl

@[simp] lemma coe_indicator_effect (s : Event X) :
    ⇑(indicator s) = (s : Set X).indicator 1 := rfl

/-- The impossible event has the impossible effect. -/
@[simp] lemma indicator_empty : indicator (∅ : Event X) = 0 :=
  Subtype.ext (DFunLike.ext _ _ fun x ↦ by simp)

/-- The certain event has the certain effect. -/
@[simp] lemma indicator_top : indicator (⊤ : Event X) = 1 :=
  Subtype.ext (DFunLike.ext _ _ fun x ↦ by simp)

/-- In each configuration the indicators of countably many disjoint events sum to the indicator
of their union. -/
lemma hasSum_indicator {ι : Type*} [Countable ι] {s : ι → Event X}
    (hd : Pairwise (Disjoint on fun i ↦ (s i : Set X))) (x : X) :
    HasSum (fun i ↦ (indicator (s i) : Observables (measurable X)) x)
      ((indicator (Event.iUnion s) : Observables (measurable X)) x) := by
  simpa only [coe_indicator, Event.coe_iUnion, HasSum, SummationFilter.unconditional_filter,
    ← Finset.indicator_biUnion_apply _ _ (hd.set_pairwise _)] using
    (tendsto_indicator_biUnion_finset _ 1 x).mono_right (pure_le_nhds _)

/-- The partial sums of the indicators of disjoint events increase to the indicator of their
union. -/
lemma isLUB_sum_indicator {s : ℕ → Event X} (hd : Pairwise (Disjoint on fun n ↦ (s n : Set X))) :
    IsLUB (range fun N ↦ ∑ n ∈ Finset.range N, (indicator (s n) : Observables (measurable X)))
      (indicator (Event.iUnion s) : Observables (measurable X)) := by
  apply isLUB_range_of_apply
  intro x
  simpa only [sum_apply, Function.comp_def] using isLUB_of_tendsto_atTop
    ((Finset.sum_mono_set_of_nonneg fun n ↦ (mem_effect_iff.mp (indicator (s n)).2 x).1).comp
      Finset.range_mono) (hasSum_indicator hd x).tendsto_sum_nat

/-- The indicators are ordered like their events. -/
lemma indicator_le_indicator_iff {s t : Event X} : indicator s ≤ indicator t ↔ s ≤ t := by
  rw [← Subtype.coe_le_coe, le_def, ← Subtype.coe_le_coe]
  constructor
  · intro h x hx
    by_contra ht
    exact (h x).not_gt (by simp [hx, ht])
  · intro h x
    exact indicator_le_indicator_of_subset h (by simp) x

/-- The indicator of an event is sharp. -/
lemma isSharp_indicator (s : Event X) : IsSharp (indicator s) := by
  have h : IsIdempotentElem (indicator s : Observables (measurable X)) := by
    apply DFunLike.ext
    intro x
    by_cases hx : x ∈ (s : Set X) <;> simp [hx]
  exact (isSharp_iff_isStarProjection _).mpr ⟨congrArg Subtype.val h.eq, (indicator s).1.2⟩

/-! ## C. Sharp effects are events -/

/-- A sharp effect only takes the values `0` and `1`. -/
lemma apply_eq_zero_or_one_of_isSharp {e : Effect (measurable X)} (he : IsSharp e) (x : X) :
    e x = 0 ∨ e x = 1 := by
  have h : IsIdempotentElem (e : Observables (measurable X)) :=
    Subtype.ext ((isSharp_iff_isStarProjection e).mp he).isIdempotentElem
  have hx : IsIdempotentElem (e x) := by
    simpa [IsIdempotentElem] using DFunLike.congr_fun h.eq x
  exact hx.eq_zero_or_one

/-- The sharp effects of a classical system are exactly its events. -/
noncomputable def sharpEffectOrderIso : Event X ≃o {e : Effect (measurable X) // IsSharp e} where
  toFun s := ⟨indicator s, isSharp_indicator s⟩
  invFun e := ⟨(e : Effect (measurable X)) ⁻¹' {1}, measurable_coe _ (measurableSet_singleton 1)⟩
  left_inv s := Subtype.ext (by ext x; simp [indicator_eq_one_iff_mem])
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    rcases apply_eq_zero_or_one_of_isSharp e.2 x with h | h <;> simp [h]
  map_rel_iff' := indicator_le_indicator_iff

end ProbabilisticTheory.Classical
