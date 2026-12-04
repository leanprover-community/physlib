/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Convex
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
- `Channel.reweight` : reweight a channel by an effect where observables admit positive products.
- `Channel.PreservesSharp` : a channel preserving sharp effects.
- `Channel.apply_eq_of_mix_eq` : the components of a genuine mixture agree with it where it gives a
  sharp effect.

## iii. Table of contents

- A. Effects under channels
- B. Reweighting a channel by an effect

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
lemma apply_eq_of_mix_eq {Φ Ψ Χ : Channel P Q} {t : unitInterval} (ht0 : 0 < t) (ht1 : t < 1)
    (h : mix Ψ Χ t = Φ) {e : P.Effect} (he : IsSharp (Φ.mapEffect e)) :
    Ψ (e : P.Observables) = Φ e :=
  (mem_extremePoints_iff_left.mp he).2 _ (Ψ.mapEffect e).2 _ (Χ.mapEffect e).2
    ⟨t, 1 - t, ht0, sub_pos.mpr ht1, add_sub_cancel _ _, DFunLike.congr_fun h (e : P.Observables)⟩

/-! ## B. Reweighting a channel by an effect -/

section Reweight

variable (p : P.Observables →ₗ[ℝ] P.Observables →ₗ[ℝ] P.Observables)
  (q : Q.Observables →ₗ[ℝ] Q.Observables →ₗ[ℝ] Q.Observables)
  (hp : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ p a b)
  (hq : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ q a b)
  (hp₁ : ∀ a, p a 1 = a) (hq₁ : ∀ a, q a 1 = a)

/-- Reweight a channel by an effect `e` using positive bilinear products. The term
`q (Φ (1 - e)) (Φ f)` restores normalization after weighting `f` by `e`. -/
def reweight (Φ : Channel P Q) (e : P.Effect) : Channel P Q :=
  .ofLinearMap (Φ.toLinearMap ∘ₗ p e + q (Φ (complement e)) ∘ₗ Φ.toLinearMap)
    (fun f hf => add_nonneg (map_nonneg Φ (hp _ _ e.2.1 hf))
      (hq _ _ (map_nonneg Φ (complement e).2.1) (map_nonneg Φ hf)))
    (by simp [hp₁, hq₁])

@[simp]
lemma reweight_apply (Φ : Channel P Q) (e : P.Effect) (f : P.Observables) :
    reweight p q hp hq hp₁ hq₁ Φ e f = Φ (p e f) + q (Φ (complement e)) (Φ f) := rfl

/-- Averaging the reweightings by an effect and its complement gives back the channel. -/
lemma mix_reweight (hp₁' : ∀ a, p 1 a = a) (hq₁' : ∀ a, q 1 a = a)
    (Φ : Channel P Q) (e : P.Effect) :
    mix (reweight p q hp hq hp₁ hq₁ Φ e) (reweight p q hp hq hp₁ hq₁ Φ (complement e))
      ⟨1 / 2, by norm_num, by norm_num⟩ = Φ := by
  ext f
  simp only [mix_apply, reweight_apply, complement_complement, coe_complement,
    map_sub, LinearMap.sub_apply, map_one, hp₁', hq₁']
  module

end Reweight

end Channel
