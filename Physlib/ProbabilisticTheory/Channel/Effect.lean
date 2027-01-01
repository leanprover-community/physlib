/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Convex
public import Physlib.ProbabilisticTheory.Channel.Norm
public import Physlib.ProbabilisticTheory.Effect.Sharp

/-!
# Effects under channels

A channel sends effects to effects and may preserve sharp effects.

## i. Overview

A channel sends effects to effects. A sharp effect can become unsharp.

A sharp effect is no genuine mixture of other effects. So if a genuine mixture of two channels
sends `e` to a sharp effect then both channels send `e` to that same effect.

## ii. Key results

- `Channel.mapEffect` : the effect a channel assigns to an effect.
- `Channel.PreservesSharp` : a channel preserving sharp effects.
- `Channel.apply_eq_of_mix` : the components of a genuine mixture agree with it where it gives a
  sharp effect.
- `Channel.ext_of_isSharp` : channels that agree on sharp effects are equal when these span a dense
  subspace.
- `Channel.isExtreme_of_preservesSharp` : a channel that preserves sharp effects is extreme when
  these span a dense subspace.

## iii. Table of contents

- A. Effects under channels
- B. Channels are determined by sharp effects

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory Effect

namespace Channel

variable {P Q : ProbabilisticTheory}

/-! ## A. Effects under channels -/

/-- The effect `Φ e` of a channel `Φ` and an effect `e`. -/
def mapEffect (Φ : Channel P Q) (e : P.Effect) : Q.Effect :=
  ⟨Φ e, map_nonneg Φ e.2.1, by simpa only [map_one] using OrderHomClass.mono Φ e.2.2⟩

@[simp]
lemma coe_mapEffect (Φ : Channel P Q) (e : P.Effect) : (Φ.mapEffect e : Q.Observables) = Φ e :=
  rfl

/-- A channel preserves sharp effects when it sends every sharp effect to a sharp effect. -/
def PreservesSharp (Φ : Channel P Q) : Prop :=
  ∀ e : P.Effect, IsSharp e → IsSharp (Φ.mapEffect e)

/-- If a genuine mixture of two channels sends `e` to a sharp effect then its first component
sends `e` to the same effect. -/
lemma apply_eq_of_mix {Ψ Χ : Channel P Q} {t : unitInterval} (ht0 : 0 < t) (ht1 : t < 1)
    {e : P.Effect} (he : IsSharp ((mix Ψ Χ t).mapEffect e)) :
    Ψ (e : P.Observables) = mix Ψ Χ t e :=
  (mem_extremePoints_iff_left.mp he).2 _ (Ψ.mapEffect e).2 _ (Χ.mapEffect e).2
    ⟨t, 1 - t, ht0, sub_pos.mpr ht1, add_sub_cancel _ _, (mix_apply Ψ Χ t e).symm⟩

/-! ## B. Channels are determined by sharp effects -/

/-- Channels that agree on sharp effects are equal when every observable is a limit of linear
combinations of sharp effects. -/
lemma ext_of_isSharp {Φ Ψ : Channel P Q}
    (hP : Dense (Submodule.span ℝ (Set.extremePoints ℝ P.Effect) : Set P.Observables))
    (h : ∀ e : P.Effect, IsSharp e → Φ (e : P.Observables) = Ψ e) : Φ = Ψ := by
  have h' : Φ.toContinuousLinearMap = Ψ.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on hP fun A hA ↦ h ⟨A, hA.1⟩ hA
  ext A
  exact DFunLike.congr_fun h' A

/-- A channel that preserves sharp effects is extreme when every observable is a limit of linear
combinations of sharp effects. -/
lemma isExtreme_of_preservesSharp {Φ : Channel P Q}
    (hP : Dense (Submodule.span ℝ (Set.extremePoints ℝ P.Effect) : Set P.Observables))
    (h : PreservesSharp Φ) : IsExtreme Φ := by
  refine isExtreme_iff_forall_mix_eq.mpr ?_
  rintro Ψ Χ t ht0 ht1 rfl
  exact ext_of_isSharp hP fun e he ↦ apply_eq_of_mix ht0 ht1 (h e he)

end Channel
