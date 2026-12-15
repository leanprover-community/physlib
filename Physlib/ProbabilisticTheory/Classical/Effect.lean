/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.SimpleFunc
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
so it is the indicator of the event on which it is `1`. Every observable is a uniform limit of
finite combinations of indicators.

## ii. Key results

- `ProbabilisticTheory.Classical.indicator` : the indicator effect of an event.
- `ProbabilisticTheory.Classical.isLUB_sum_indicator` : the partial sums of the indicators of
  disjoint events increase to the indicator of their union.
- `ProbabilisticTheory.Classical.sharpEffectOrderIso` : the sharp effects are exactly the events.
- `ProbabilisticTheory.Classical.dense_span_indicator` : the indicators span a dense subspace of
  the observables.

## iii. Table of contents

- A. Indicators of events
- B. Sharp effects are events
- C. Indicators span the observables

## iv. References

-/

@[expose] public section

open Set Function ProbabilisticTheory.Effect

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

/-! ## C. Indicators span the observables -/

/-- The indicators of events span a dense subspace of the observables. Rounding an observable down
to multiples of `2⁻ⁿ` gives a finite combination of indicators within `2⁻ⁿ` of it. -/
lemma dense_span_indicator : Dense (Submodule.span ℝ
    (range fun s : Event X ↦ (indicator s : Observables (measurable X))) :
      Set (Observables (measurable X))) := by
  intro f
  let g := MeasureTheory.SimpleFunc.dyadicApprox f (measurable_coe f) (exists_abs_le f)
  let F n : Observables (measurable X) :=
    ∑ y ∈ (g n).range, y • indicator ⟨g n ⁻¹' {y}, (g n).measurableSet_fiber y⟩
  have hF n x : F n x = g n x := by
    simpa [F, sum_apply] using (g n).sum_range_mul_indicator x
  refine mem_closure_of_tendsto (f := F) (b := Filter.atTop) ?_ (.of_forall fun n ↦
    Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ y (Submodule.subset_span ⟨_, rfl⟩))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
  have h x := abs_le.mp (MeasureTheory.SimpleFunc.abs_dyadicApprox_sub_le f (measurable_coe f)
    (exists_abs_le f) n x)
  change orderUnitNorm _ ≤ ((2 : ℝ) ^ n)⁻¹
  refine orderUnitNorm_le_iff.mpr ⟨by positivity, le_def.mpr fun x ↦ ?_, le_def.mpr fun x ↦ ?_⟩
  · simpa [hF] using (h x).1
  · simpa [hF] using (h x).2

end ProbabilisticTheory.Classical
