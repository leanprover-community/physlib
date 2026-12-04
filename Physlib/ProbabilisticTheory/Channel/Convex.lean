/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Module.Field

/-!
# Convex spaces of channels

Random choice between channels and convexity of the resulting space of linear maps.

## i. Overview

A random choice between two channels is again a channel: their convex combination preserves
positivity and the certain outcome. Channels therefore form a convex set inside the real
linear maps between their observable spaces. States inherit this construction as channels
into ℝ.

A channel is extreme when it is no genuine mixture of two other channels. It cannot be built by
tossing a coin between two different devices, so it adds no randomness of its own.

## ii. Key results

- `Channel.mix` : choose between two channels with a specified probability.
- `Channel.channelSpace_convex` : channels form a convex set of linear maps.
- `Channel.mem_openSegment_iff_exists_mix` : genuine mixtures describe open segments.
- `Channel.IsExtreme` : extreme channels are extreme points of the channel space.
- `Channel.isExtreme_iff_forall_mix_eq` : a channel is extreme exactly when every genuine
  mixture giving it is trivial.

- `Channel.IsExtreme.perturbation_eq_zero` : an extreme channel admits only a zero two-sided
  perturbation.

## iii. Table of contents

- A. Mixing channels
- B. The convex channel space
- C. Extreme channels

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory unitInterval

namespace Channel

variable {P Q : ProbabilisticTheory}

/-! ## A. Mixing channels -/

/-- Choose the first channel with probability `t` and the second with probability `1 - t`. -/
def mix (Φ Ψ : Channel P Q) (t : unitInterval) : Channel P Q :=
  .ofLinearMap ((t : ℝ) • Φ.toLinearMap + (1 - (t : ℝ)) • Ψ.toLinearMap)
    (fun A hA => add_nonneg (smul_nonneg t.2.1 (map_nonneg Φ hA))
      (smul_nonneg (sub_nonneg.mpr t.2.2) (map_nonneg Ψ hA))) (by simp [← add_smul])

/-- A channel mixture acts by the corresponding convex combination of outputs. -/
@[simp]
lemma mix_apply (Φ Ψ : Channel P Q) (t : unitInterval) (A : P.Observables) :
    mix Φ Ψ t A = (t : ℝ) • Φ A + (1 - (t : ℝ)) • Ψ A := rfl

/-- The linear map of a channel mixture is the same convex combination of linear maps. -/
lemma toLinearMap_mix (Φ Ψ : Channel P Q) (t : unitInterval) :
    (mix Φ Ψ t).toLinearMap = (t : ℝ) • Φ.toLinearMap + (1 - (t : ℝ)) • Ψ.toLinearMap := rfl

/-- Swapping the channels swaps their probabilities. -/
lemma mix_symm (Φ Ψ : Channel P Q) (t : unitInterval) : mix Φ Ψ t = mix Ψ Φ (σ t) := by
  ext A
  simp [mix_apply, add_comm]

/-! ## B. The convex channel space -/

/-- Channels viewed as a subset of the real linear maps between observable spaces. -/
def channelSpace : Set (P.Observables →ₗ[ℝ] Q.Observables) :=
  Set.range (PositiveLinearMap.toLinearMap ∘ toPositiveLinearMap (P := P) (Q := Q))

/-- Channels form a convex set in the space of real linear maps. -/
lemma channelSpace_convex : Convex ℝ (channelSpace (P := P) (Q := Q)) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨Φ, rfl⟩ _ ⟨Ψ, rfl⟩ x hx
  obtain ⟨t, ht, rfl⟩ := (by rwa [segment_symm, segment_eq_image] at hx)
  exact ⟨mix Φ Ψ ⟨t, ht⟩, by
    simpa only [Function.comp_apply, add_comm] using toLinearMap_mix Φ Ψ ⟨t, ht⟩⟩

/-- Open segments between channels consist exactly of their genuine mixtures. -/
lemma mem_openSegment_iff_exists_mix (Φ Ψ Χ : Channel P Q) :
    Φ.toLinearMap ∈ openSegment ℝ Ψ.toLinearMap Χ.toLinearMap ↔
      ∃ t : unitInterval, 0 < t ∧ t < 1 ∧ mix Ψ Χ t = Φ := by
  rw [openSegment_symm, openSegment_eq_image]
  simp only [Set.mem_image, Set.mem_Ioo, Subtype.exists,
    ← toLinearMap_injective.eq_iff, toLinearMap_mix, add_comm]
  aesop (add safe forward le_of_lt)

/-! ## C. Extreme channels -/

/-- A channel is extreme when it is an extreme point of the channel space. -/
def IsExtreme (Φ : Channel P Q) : Prop := Φ.toLinearMap ∈ channelSpace.extremePoints ℝ

/-- A channel `Φ` is extreme exactly when every genuine mixture of `Ψ` and `Χ` giving `Φ` has
`Ψ = Φ`. -/
lemma isExtreme_iff_forall_mix_eq {Φ : Channel P Q} :
    Φ.IsExtreme ↔ ∀ Ψ Χ t, 0 < t → t < 1 → mix Ψ Χ t = Φ → Ψ = Φ := by
  simp only [IsExtreme, mem_extremePoints_iff_left, channelSpace, Set.forall_mem_range,
    Function.comp_apply, toLinearMap_injective.eq_iff, mem_openSegment_iff_exists_mix,
    forall_exists_index, and_imp]
  exact and_iff_right ⟨Φ, rfl⟩

/-- A two-sided perturbation of an extreme channel that vanishes at the unit is zero.
The bound on positive observables ensures both perturbed maps are positive. -/
lemma IsExtreme.perturbation_eq_zero {Φ : Channel P Q} (h : Φ.IsExtreme)
    (D : P.Observables →ₗ[ℝ] Q.Observables) (hD : D 1 = 0)
    (hbound : ∀ a, 0 ≤ a → -Φ a ≤ D a ∧ D a ≤ Φ a) : D = 0 := by
  let L := Channel.ofLinearMap (Φ.toLinearMap + D)
    (fun a ha => neg_le_iff_add_nonneg'.mp (hbound a ha).1) (by simp [hD])
  let R := Channel.ofLinearMap (Φ.toLinearMap - D)
    (fun a ha => sub_nonneg.mpr (hbound a ha).2) (by simp [hD])
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : mix L R t = Φ := by
    ext a
    change (1 / 2 : ℝ) • (Φ a + D a) + (1 - 1 / 2 : ℝ) • (Φ a - D a) = Φ a
    module
  have hL := isExtreme_iff_forall_mix_eq.mp h L R t (by change (0 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 1; norm_num) hm
  exact add_left_cancel (show Φ.toLinearMap + D = Φ.toLinearMap + 0 from
    (congrArg (fun Ψ : Channel P Q => Ψ.toLinearMap) hL).trans (add_zero _).symm)

/-- The first component of a genuine mixture giving a normal channel is normal. -/
lemma IsNormal.of_mix {Φ Ψ : Channel P Q} {t : unitInterval} (ht : 0 < t)
    (h : (Channel.mix Φ Ψ t).IsNormal) : Φ.IsNormal := by
  intro f a hf ha
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact OrderHomClass.mono Φ (ha.1 ⟨n, rfl⟩)
  apply (smul_le_smul_iff_of_pos_left (show 0 < (t : ℝ) from ht)).mp
  apply (add_le_add_iff_right ((1 - (t : ℝ)) • Ψ a)).mp
  apply (h f a hf ha).2
  rintro _ ⟨n, rfl⟩
  exact add_le_add (smul_le_smul_of_nonneg_left (hb ⟨n, rfl⟩) t.2.1)
    (smul_le_smul_of_nonneg_left (OrderHomClass.mono Ψ (ha.1 ⟨n, rfl⟩)) (sub_nonneg.mpr t.2.2))

end Channel
