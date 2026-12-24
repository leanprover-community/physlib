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
indicators increase to the indicator of the union. Every indicator is a sharp effect. An observable
with finitely many values is a finite linear combination of indicators.

The sharp effects are exactly the indicators. A sharp effect only takes the values `0` and `1`,
so it is the indicator of the event on which it is `1`.

If observables `fₙ` increase to an observable `g`, then for every `ε > 0` the events on which `fₙ`
is within `ε` of `g` increase and exhaust all outcomes.

## ii. Key results

- `ProbabilisticTheory.Classical.indicator` : the indicator effect of an event.
- `ProbabilisticTheory.Classical.isLUB_sum_indicator` : the partial sums of the indicators of
  disjoint events increase to the indicator of their union.
- `ProbabilisticTheory.Classical.sharpEffectOrderIso` : the sharp effects are exactly the events.
- `ProbabilisticTheory.Classical.eventSubLe` : the event that an observable is at most `ε` below
  another.
- `ProbabilisticTheory.Classical.iUnion_eventSubLe` : observables that increase to `g` are within
  `ε` of `g` on events that exhaust all outcomes.

## iii. Table of contents

- A. Indicators of events
- B. Sharp effects are events
- C. Events on which an observable is close to another

## iv. References

* None.

-/

@[expose] public section

open Set Function MeasureTheory ProbabilisticTheory.Effect

namespace ProbabilisticTheory.Classical

variable {X : Type*} [MeasurableSpace X]

/-! ## A. Indicators of events -/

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

/-- The function that is `1` on an event and `0` elsewhere is the indicator of the event. -/
@[simp]
lemma observablesOfSimpleFunc_piecewise_eq_indicator (s : Event X) :
    observablesOfSimpleFunc (.piecewise s s.2 1 0) = (indicator s : Observables (measurable X)) :=
  DFunLike.ext _ _ (by simp [Set.indicator, Set.piecewise])

/-- An observable with finitely many values is a finite linear combination of event indicators. -/
lemma observablesOfSimpleFunc_eq_sum_indicator (g : SimpleFunc X ℝ) :
    observablesOfSimpleFunc g = ∑ y ∈ g.range,
      y • (indicator ⟨g ⁻¹' {y}, g.measurableSet_preimage _⟩ : Observables (measurable X)) := by
  apply DFunLike.ext
  intro x
  simp only [sum_apply, smul_apply, coe_indicator, coe_observablesOfSimpleFunc]
  symm
  rw [Finset.sum_eq_single_of_mem (g x) (g.mem_range_self x)]
  · simp
  · intro y _ hy
    rw [Set.indicator_of_notMem (show x ∉ g ⁻¹' {y} from hy.symm), smul_zero]

/-- Channels that agree on the indicators of events agree on observables with finitely many
values, which are finite combinations of indicators. -/
lemma apply_observablesOfSimpleFunc_eq_of_indicator {Q : ProbabilisticTheory}
    {φ ψ : Channel (measurable X) Q} (h : ∀ s : Event X, φ (indicator s) = ψ (indicator s))
    (g : SimpleFunc X ℝ) : φ (observablesOfSimpleFunc g) = ψ (observablesOfSimpleFunc g) := by
  simp [observablesOfSimpleFunc_eq_sum_indicator, h]

/-- The indicators of disjoint events add up to the indicator of their union. -/
lemma indicator_union {s t : Event X} (h : Disjoint (s : Set X) t) :
    (indicator (s ∪ t) : Observables (measurable X)) = indicator s + indicator t :=
  DFunLike.ext _ _ (by simp [Set.indicator_union_of_disjoint h])

/-- A larger event has a larger indicator. -/
lemma monotone_indicator : Monotone (indicator : Event X → Effect (measurable X)) := by
  intro s t hst
  exact le_def.mpr (Set.indicator_le_indicator_of_subset hst (by simp))

/-- The indicators of increasing events increase to the indicator of their union. -/
lemma isLUB_indicator_iUnion {s : ℕ → Event X} (hs : Monotone s) :
    IsLUB (range (Subtype.val ∘ indicator ∘ s)) (indicator (Event.iUnion s) : Observables _) := by
  apply isLUB_range_of_apply
  intro x
  apply isLUB_of_tendsto_atTop
  · intro m n hmn
    exact le_def.mp (monotone_indicator (hs hmn)) x
  · simpa [Function.comp_def] using
      (Monotone.tendsto_indicator (Subtype.val ∘ s) ((Subtype.val_monotone _).comp hs) 1
        x).mono_right (pure_le_nhds _)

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

/-! ## B. Sharp effects are events -/

/-- A classical effect is sharp exactly when it only takes the values `0` and `1`. -/
lemma isSharp_iff_forall_apply_eq_zero_or_one {e : Effect (measurable X)} :
    IsSharp e ↔ ∀ x, e x = 0 ∨ e x = 1 := by
  refine ⟨fun he x ↦ ?_, fun h ↦ ?_⟩
  · have h : IsIdempotentElem (e : Observables (measurable X)) :=
      Subtype.ext ((isSharp_iff_isStarProjection e).mp he).isIdempotentElem
    have hx : IsIdempotentElem (e x) := by simpa [IsIdempotentElem] using DFunLike.congr_fun h.eq x
    exact hx.eq_zero_or_one
  · have h' : IsIdempotentElem (e : Observables (measurable X)) := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      rcases h x with h | h <;> simp [h]
    exact (isSharp_iff_isStarProjection _).mpr ⟨congrArg Subtype.val h'.eq, e.1.2⟩

/-- The indicator of an event is sharp. -/
lemma isSharp_indicator (s : Event X) : IsSharp (indicator s) := by
  refine isSharp_iff_forall_apply_eq_zero_or_one.mpr fun x ↦ ?_
  by_cases hx : x ∈ (s : Set X) <;> simp [hx]

/-- The sharp effects of a classical system are exactly its events. -/
noncomputable def sharpEffectOrderIso : Event X ≃o {e : Effect (measurable X) // IsSharp e} where
  toFun s := ⟨indicator s, isSharp_indicator s⟩
  invFun e := ⟨(e : Effect (measurable X)) ⁻¹' {1}, measurable_coe _ (measurableSet_singleton 1)⟩
  left_inv s := Subtype.ext (by ext x; simp [indicator_eq_one_iff_mem])
  right_inv e := by
    refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
    rcases isSharp_iff_forall_apply_eq_zero_or_one.mp e.2 x with h | h <;> simp [h]
  map_rel_iff' := indicator_le_indicator_iff

@[simp]
lemma coe_sharpEffectOrderIso_apply (s : Event X) :
    (sharpEffectOrderIso s : Effect (measurable X)) = indicator s := rfl

/-! ## C. Events on which an observable is close to another -/

/-- The event that `g - f ≤ ε`, on which the observable `f` is at most `ε` below `g`. -/
def eventSubLe (g f : Observables (measurable X)) (ε : ℝ) : Event X :=
  ⟨{x | g x - f x ≤ ε}, measurableSet_le ((measurable_coe g).sub (measurable_coe f))
    measurable_const⟩

lemma mem_eventSubLe {f g : Observables (measurable X)} {ε : ℝ} {x : X} :
    x ∈ (eventSubLe g f ε : Set X) ↔ g x - f x ≤ ε := Iff.rfl

variable {f : ℕ → Observables (measurable X)} {g : Observables (measurable X)} {ε : ℝ}

/-- For increasing observables `f n` the events that `f n` is at most `ε` below `g` increase. -/
lemma monotone_eventSubLe (hf : Monotone f) : Monotone fun n ↦ eventSubLe g (f n) ε := by
  intro m n hmn x hx
  exact (sub_le_sub_left (le_def.mp (hf hmn) x) _).trans hx

/-- Observables that increase to `g` are within `ε` of `g` on events that exhaust all outcomes. -/
lemma iUnion_eventSubLe (hg : IsLUB (range f) g) (hε : 0 < ε) :
    Event.iUnion (fun n ↦ eventSubLe g (f n) ε) = ⊤ := by
  refine Subtype.ext (eq_univ_of_forall ?_)
  intro x
  obtain ⟨_, ⟨n, rfl⟩, h, -⟩ := (isLUB_range_apply hg x).exists_between (sub_lt_self _ hε)
  exact mem_iUnion.mpr ⟨n, sub_le_comm.mp h.le⟩

/-- For `f₀ ≤ f` the difference `g - f` is at most `ε` on the event that `f` is at most `ε` below
`g`. On the other outcomes it is at most `ε + K` for any `K ≥ ‖g - f₀‖`. -/
lemma sub_le_add_smul_one_sub_indicator {f₀ f g : Observables (measurable X)} {ε K : ℝ}
    (h₀ : f₀ ≤ f) (hε : 0 ≤ ε) (hK : ‖g - f₀‖ ≤ K) :
    g - f ≤ ε • 1 + K • (1 - indicator (eventSubLe g f ε) : Observables (measurable X)) := by
  refine le_def.mpr ?_
  intro x
  have h := (le_abs_self _).trans (((norm_le_iff (norm_nonneg (g - f₀))).mp le_rfl x).trans hK)
  have h₀' := le_def.mp h₀ x
  rw [sub_apply] at h
  have h' : g x ≤ ε + K + f x := by linarith
  by_cases hx : x ∈ (eventSubLe g f ε : Set X)
  · simpa [hx] using sub_le_iff_le_add.mp (mem_eventSubLe.mp hx)
  · simpa [hx] using h'

end ProbabilisticTheory.Classical
