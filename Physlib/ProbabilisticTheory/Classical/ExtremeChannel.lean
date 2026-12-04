/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Effect
public import Physlib.ProbabilisticTheory.Classical.NormalChannel

/-!
# Extreme classical channels

A normal classical channel is extreme exactly when it preserves sharp effects.

## i. Overview

An extreme classical channel assigns probability zero or one to each event in each output
configuration. For normal channels the converse holds. In any genuine mixture giving such a
channel both components must agree on every event. Normality makes those values determine the
channels.

## ii. Key results

- `ProbabilisticTheory.Classical.isExtreme_iff_preservesSharp` : a normal classical channel is
  extreme exactly when it preserves sharp effects.

## iii. Table of contents

- A. Reweighting a channel by an effect
- B. Extreme channels preserve sharp effects

## iv. References

* None.

-/

@[expose] public section

open Channel ProbabilisticTheory.Effect

namespace ProbabilisticTheory.Classical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## A. Reweighting a channel by an effect -/

/-- Weight `Φ` by `e` and restore normalization with a multiple of `Φ`. -/
noncomputable def reweight (Φ : Channel (measurable X) (measurable Y)) (e : Effect (measurable X)) :
    Channel (measurable X) (measurable Y) :=
  .ofLinearMap (Φ.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (e : Observables (measurable X)) +
      LinearMap.mulLeft ℝ (Φ (complement e)) ∘ₗ Φ.toLinearMap)
    (by
      intro f hf
      exact add_nonneg (map_nonneg Φ (mul_nonneg e.2.1 hf))
        (mul_nonneg (map_nonneg Φ (complement e).2.1) (map_nonneg Φ hf)))
    (by simp)

@[simp]
lemma reweight_apply (Φ : Channel (measurable X) (measurable Y)) (e : Effect (measurable X))
    (f : Observables (measurable X)) :
    reweight Φ e f = Φ (e * f) + Φ (complement e) * Φ f := rfl

/-- Averaging the reweightings by an effect and its complement gives back the channel. -/
lemma mix_reweight (Φ : Channel (measurable X) (measurable Y)) (e : Effect (measurable X)) :
    mix (reweight Φ e) (reweight Φ (complement e)) ⟨1 / 2, by norm_num, by norm_num⟩ = Φ := by
  ext f
  simp only [mix_apply, reweight_apply, complement_complement, coe_complement, sub_mul, one_mul,
    map_sub, map_one]
  module

/-! ## B. Extreme channels preserve sharp effects -/

/-- An extreme classical channel preserves sharp effects. -/
lemma preservesSharp_of_isExtreme {Φ : Channel (measurable X) (measurable Y)} (h : Φ.IsExtreme) :
    Φ.PreservesSharp := by
  intro e he
  have hr := isExtreme_iff_forall_mix_eq.mp h _ _ _ (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num) (mix_reweight Φ e)
  have he2 : IsIdempotentElem (e : Observables (measurable X)) :=
    Subtype.ext ((isSharp_iff_isStarProjection e).mp he).isIdempotentElem
  have hΦ : IsIdempotentElem (Φ e) := by
    have := DFunLike.congr_fun hr (e : Observables (measurable X))
    rwa [reweight_apply, he2.eq, coe_complement, map_sub, map_one, add_eq_left, sub_mul, one_mul,
      sub_eq_zero, eq_comm] at this
  exact (isSharp_iff_isStarProjection _).mpr ⟨congrArg Subtype.val hΦ.eq, (Φ.mapEffect e).1.2⟩

/-- A normal classical channel is extreme exactly when it preserves sharp effects. -/
lemma isExtreme_iff_preservesSharp {Φ : Channel (measurable X) (measurable Y)} (hΦ : Φ.IsNormal) :
    Φ.IsExtreme ↔ Φ.PreservesSharp := by
  refine ⟨preservesSharp_of_isExtreme, ?_⟩
  intro h
  rw [isExtreme_iff_forall_mix_eq]
  intro Ψ Χ t ht0 ht1 hm
  have hΨ : Ψ.IsNormal := IsNormal.of_mix ht0 (hm ▸ hΦ)
  ext f
  apply DFunLike.ext
  intro y
  have hy := ext_of_isNormal (isNormal_dirac_comap Ψ hΨ y) (isNormal_dirac_comap Φ hΦ y) ?_
  · exact DFunLike.congr_fun hy f
  · intro s
    exact DFunLike.congr_fun (apply_eq_of_mix_eq ht0 ht1 hm (h _ (isSharp_indicator s))) y

end ProbabilisticTheory.Classical
