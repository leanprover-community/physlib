/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Physlib.ProbabilisticTheory.Channel.Convex

/-!
# Extreme channels

The channels that are no genuine mixture of two other channels.

## i. Overview

A channel is extreme when it is no genuine mixture of two other channels. It cannot be built by
tossing a coin between two different devices, so it adds no randomness of its own. The extreme
channels into ℝ are the pure states.

## ii. Key results

- `Channel.IsExtreme` : extreme channels are extreme points of the channel space.
- `Channel.isExtreme_iff_forall_mix_eq` : a channel is extreme exactly when every genuine
  mixture giving it is trivial.
- `Channel.perturbation_eq_zero_of_isExtreme` : an extreme channel admits only a zero two-sided
  perturbation.

## iii. Table of contents

- A. Extreme channels
- B. Perturbations of extreme channels

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory

namespace Channel

variable {P Q : ProbabilisticTheory}

/-! ## A. Extreme channels -/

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

/-! ## B. Perturbations of extreme channels -/

/-- If adding and subtracting a unit-annihilating perturbation both give positive maps
then the perturbation of an extreme channel is zero. -/
lemma perturbation_eq_zero_of_isExtreme {Φ : Channel P Q} (h : IsExtreme Φ)
    (D : P.Observables →ₗ[ℝ] Q.Observables) (hD : D 1 = 0)
    (hplus : ∀ a, 0 ≤ a → 0 ≤ Φ a + D a)
    (hminus : ∀ a, 0 ≤ a → 0 ≤ Φ a - D a) : D = 0 := by
  let L := Channel.ofLinearMap (Φ.toLinearMap + D) hplus (by simp [hD])
  let R := Channel.ofLinearMap (Φ.toLinearMap - D) hminus (by simp [hD])
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : mix L R t = Φ := by
    ext a
    change (1 / 2 : ℝ) • (Φ a + D a) + (1 - 1 / 2 : ℝ) • (Φ a - D a) = Φ a
    module
  have hL := isExtreme_iff_forall_mix_eq.mp h L R t (by change (0 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 1; norm_num) hm
  exact add_left_cancel (show Φ.toLinearMap + D = Φ.toLinearMap + 0 from
    (congrArg (fun Ψ : Channel P Q => Ψ.toLinearMap) hL).trans (add_zero _).symm)

/-- An extreme channel admits only the zero perturbation among those bounded by a multiple of the
channel. -/
lemma perturbation_eq_zero_of_isExtreme_of_le_nsmul {Φ : Channel P Q} (h : IsExtreme Φ)
    (D : P.Observables →ₗ[ℝ] Q.Observables) (n : ℕ) (hD : D 1 = 0)
    (hplus : ∀ a, 0 ≤ a → 0 ≤ n • Φ a + D a) (hminus : ∀ a, 0 ≤ a → 0 ≤ n • Φ a - D a) :
    D = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h0 := perturbation_eq_zero_of_isExtreme h (((n : ℝ) + 1)⁻¹ • D) (by simp [hD]) ?_ ?_
  · simpa [hn.ne'] using h0
  · intro a ha
    refine (smul_le_smul_iff_of_pos_left hn).mp ?_
    simpa [smul_smul, hn.ne', add_smul, Nat.cast_smul_eq_nsmul, add_right_comm] using
      add_nonneg (hplus a ha) (map_nonneg Φ ha)
  · intro a ha
    refine (smul_le_smul_iff_of_pos_left hn).mp ?_
    simpa [smul_sub, smul_smul, hn.ne', add_smul, Nat.cast_smul_eq_nsmul, sub_add_eq_add_sub,
      -sub_nonneg] using add_nonneg (hminus a ha) (map_nonneg Φ ha)

end Channel
