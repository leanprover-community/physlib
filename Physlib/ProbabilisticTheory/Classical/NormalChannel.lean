/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Effect
public import Physlib.ProbabilisticTheory.Classical.NormalState
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Normal classical channels

The normal channels between classical systems are the Markov kernels between their
configuration spaces.

## i. Overview

A Markov kernel `κ` describes a random change of the configuration. For a system that starts at
`x` it gives the probability distribution `κ x` of the new configuration. This distribution
depends measurably on `x`.

A Markov kernel gives the normal channel that turns an observable `f` into its expected value
`x ↦ ∫ f d(κ x)` after the change. Every normal channel arises this way from a unique Markov
kernel.

A normal channel is extreme exactly when its Markov kernel is deterministic.

## ii. Key results

- `ProbabilisticTheory.Classical.ofKernel` : the channel of a Markov kernel.
- `ProbabilisticTheory.Classical.ofDistribution_comap_ofKernel` : a Markov kernel evolves
  probability distributions in the Schrödinger picture.
- `ProbabilisticTheory.Classical.toKernel` : the Markov kernel of a normal channel.
- `ProbabilisticTheory.Classical.kernelEquiv` : normal channels are Markov kernels.
- `ProbabilisticTheory.Classical.isExtreme_iff_preservesSharp` : a normal classical channel is
  extreme exactly when it preserves sharp effects.
- `ProbabilisticTheory.Classical.isExtreme_iff_isDeterministic` : an extreme normal channel has
  a deterministic kernel and conversely.

## iii. Table of contents

- A. Channels of Markov kernels
- B. Markov kernels of normal channels
- C. Normal channels are Markov kernels
- D. Extreme channels preserve sharp effects
- E. Extreme channels have deterministic kernels

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open Channel MeasureTheory ProbabilityTheory ProbabilisticTheory.Effect

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (κ : Kernel Y X) [IsMarkovKernel κ]

/-! ## A. Channels of Markov kernels -/

/-- The average `x ↦ ∫ f d(κ x)` of an observable against a Markov kernel. -/
noncomputable def average (f : Observables (measurable X)) : Observables (measurable Y) :=
  ofFun (fun x ↦ ∫ y, f y ∂(κ x))
    (measurable_coe f).stronglyMeasurable.integral_kernel.measurable
    (by
      obtain ⟨C, hC⟩ := exists_abs_le f
      use C
      intro x
      simpa using norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (.of_forall hC))

/-- The channel of a Markov kernel `κ` turns each observable into its average against `κ`. -/
noncomputable def ofKernel : Channel (measurable X) (measurable Y) :=
  .ofLinearMap
    { toFun := average κ
      map_add' f g := by
        apply DFunLike.ext
        intro x
        exact map_add (ofDistribution (κ x)) f g
      map_smul' c f := by
        apply DFunLike.ext
        intro x
        rw [RingHom.id_apply, smul_apply]
        exact map_smul (ofDistribution (κ x)) c f }
    (by
      intro f hf
      rw [le_def]
      intro x
      exact map_nonneg (ofDistribution (κ x)) hf)
    (by
      apply DFunLike.ext
      intro x
      exact map_one (ofDistribution (κ x)))

@[simp]
lemma ofKernel_apply (f : Observables (measurable X)) (x : Y) :
    ofKernel κ f x = ∫ y, f y ∂(κ x) := rfl

/-- The channel of a Markov kernel is normal. -/
lemma isNormal_ofKernel : IsNormal (ofKernel κ) := by
  intro f g hf hg
  apply isLUB_range_of_apply
  intro x
  exact isNormal_ofDistribution (κ x) f g hf hg

/-- In the Schrödinger picture a probability distribution `μ` of configurations evolves by the
Markov kernel `κ` to the distribution `κ ∘ₘ μ`. -/
lemma ofDistribution_comap_ofKernel (μ : Measure Y) [IsProbabilityMeasure μ] :
    (ofDistribution μ).comap (ofKernel κ) = ofDistribution (κ ∘ₘ μ) := by
  ext f
  have h := integrable f (κ ∘ₘ μ)
  rw [Measure.comp_eq_comp_const_apply] at h
  simp only [State.comap_apply, ofDistribution_apply, ofKernel_apply]
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp h, Kernel.const_apply]

/-! ## B. Markov kernels of normal channels -/

variable (K : Channel (measurable X) (measurable Y)) (hK : IsNormal K)

include hK in
/-- A normal channel turns each Dirac state into a normal state. -/
lemma isNormal_dirac_comap (x : Y) : IsNormal ((dirac _ x).comap K) :=
  hK.comp (isNormal_dirac x)

/-- The Markov kernel of a normal channel `K` gives at `x` the probability distribution of the
state `f ↦ K f x`. -/
noncomputable def toKernel : Kernel Y X where
  toFun x := distribution ((dirac _ x).comap K) (isNormal_dirac_comap K hK x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [distribution_apply _ _ ⟨s, hs⟩]
    exact ENNReal.measurable_ofReal.comp (measurable_coe (K (indicator ⟨s, hs⟩)))

lemma toKernel_apply (s : Event X) (x : Y) :
    toKernel K hK x s = ENNReal.ofReal (K (indicator s) x) :=
  distribution_apply _ (isNormal_dirac_comap K hK x) s

instance : IsMarkovKernel (toKernel K hK) where
  isProbabilityMeasure x := inferInstanceAs <|
    IsProbabilityMeasure (distribution ((dirac _ x).comap K) (isNormal_dirac_comap K hK x))

/-! ## C. Normal channels are Markov kernels -/

/-- A normal channel is the channel of its Markov kernel. -/
lemma ofKernel_toKernel : ofKernel (toKernel K hK) = K := by
  ext f
  apply DFunLike.ext
  intro x
  exact DFunLike.congr_fun (ofDistribution_distribution _ (isNormal_dirac_comap K hK x)) f

/-- A Markov kernel is the kernel of its channel. -/
lemma toKernel_ofKernel :
    toKernel (ofKernel κ) (isNormal_ofKernel κ) = κ := by
  ext x s hs
  rw [toKernel_apply _ _ ⟨s, hs⟩, ofKernel_apply, coe_indicator, integral_indicator_one hs,
    ofReal_measureReal]

/-- The normal channels between two classical systems are the Markov kernels between their
configuration spaces. -/
noncomputable def kernelEquiv : {K : Channel (measurable X) (measurable Y) // IsNormal K} ≃
    {κ : Kernel Y X // IsMarkovKernel κ} where
  toFun K := ⟨toKernel K.1 K.2, inferInstance⟩
  invFun κ := have := κ.2; ⟨ofKernel κ.1, isNormal_ofKernel κ.1⟩
  left_inv K := Subtype.ext (ofKernel_toKernel K.1 K.2)
  right_inv κ := have := κ.2; Subtype.ext (toKernel_ofKernel κ.1)

/-! ## D. Extreme channels preserve sharp effects

A normal classical channel is extreme exactly when it preserves sharp effects.
A sharp classical effect is the indicator of an event.

-/

/-- An extreme classical channel is multiplicative when one factor is an effect. -/
lemma map_effect_mul_of_isExtreme {Φ : Channel (measurable X) (measurable Y)} (h : IsExtreme Φ)
    (e : Effect (measurable X)) (f : Observables (measurable X)) :
    Φ (e * f) = Φ e * Φ f := by
  let D := Φ.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (e : Observables (measurable X)) -
    LinearMap.mulLeft ℝ (Φ e) ∘ₗ Φ.toLinearMap
  have hD (f : Observables (measurable X)) : D f = Φ (e * f) - Φ e * Φ f := rfl
  have hzero : D = 0 := by
    refine perturbation_eq_zero_of_isExtreme h D (by simp [hD]) ?_ ?_
    · intro f hf
      rw [hD, ← add_sub_assoc]
      exact sub_nonneg.mpr ((mul_le_of_le_one_left (map_nonneg Φ hf) (Φ.mapEffect e).2.2).trans
        (le_add_of_nonneg_right (map_nonneg Φ (mul_nonneg e.2.1 hf))))
    · intro f hf
      rw [hD, sub_nonneg]
      exact (sub_le_self _ (mul_nonneg (map_nonneg Φ e.2.1) (map_nonneg Φ hf))).trans
        (OrderHomClass.mono Φ (mul_le_of_le_one_left hf e.2.2))
  simpa only [hD, LinearMap.zero_apply, sub_eq_zero] using LinearMap.congr_fun hzero f

/-- An extreme classical channel preserves sharp effects. -/
lemma preservesSharp_of_isExtreme {Φ : Channel (measurable X) (measurable Y)} (h : IsExtreme Φ) :
    PreservesSharp Φ := by
  intro e he
  have he2 : IsIdempotentElem (e : Observables (measurable X)) :=
    Subtype.ext ((isSharp_iff_isStarProjection e).mp he).isIdempotentElem
  have hΦ : Φ e = Φ e * Φ e := by
    simpa only [he2.eq] using map_effect_mul_of_isExtreme h e (e : Observables (measurable X))
  exact (isSharp_iff_isStarProjection _).mpr ⟨congrArg Subtype.val hΦ.symm, (Φ.mapEffect e).1.2⟩

/-- A normal classical channel is extreme exactly when it preserves sharp effects. -/
lemma isExtreme_iff_preservesSharp {Φ : Channel (measurable X) (measurable Y)} (hΦ : IsNormal Φ) :
    IsExtreme Φ ↔ PreservesSharp Φ := by
  refine ⟨preservesSharp_of_isExtreme, fun h => isExtreme_iff_forall_mix_eq.mpr ?_⟩
  intro Ψ Χ t ht0 ht1 hm
  subst Φ
  have hΨ : IsNormal Ψ := isNormal_of_mix ht0 hΦ
  exact Channel.ext fun f => DFunLike.ext _ _ fun y =>
    DFunLike.congr_fun (ext_of_isNormal (isNormal_dirac_comap Ψ hΨ y)
      (isNormal_dirac_comap _ hΦ y) fun s =>
        DFunLike.congr_fun (apply_eq_of_mix ht0 ht1 (h _ (isSharp_indicator s))) y) f

/-! ## E. Extreme channels have deterministic kernels -/

/-- A normal channel that keeps sharp effects sharp gives every event probability zero or one, so
its Markov kernel is deterministic. -/
lemma isDeterministic_of_preservesSharp {Φ : Channel (measurable X) (measurable Y)}
    (hΦ : Φ.IsNormal) (h : PreservesSharp Φ) : IsDeterministic (toKernel Φ hΦ) := by
  refine (Kernel.isDeterministic_iff_isZeroOneMeasure _).mpr fun y ↦ ⟨fun s hs ↦ ?_⟩
  have hy := isSharp_iff_forall_apply_eq_zero_or_one.mp (h _ (isSharp_indicator ⟨s, hs⟩)) y
  rw [← Effect.coe_coe, Channel.coe_mapEffect] at hy
  rw [toKernel_apply _ _ ⟨s, hs⟩]
  rcases hy with hy | hy <;> simp [hy]

/-- A normal channel with a deterministic Markov kernel sends events to events. -/
lemma preservesSharp_of_isDeterministic {Φ : Channel (measurable X) (measurable Y)}
    (hΦ : Φ.IsNormal) (h : IsDeterministic (toKernel Φ hΦ)) : PreservesSharp Φ := by
  intro e he
  obtain ⟨s, hs⟩ := sharpEffectOrderIso.surjective ⟨e, he⟩
  obtain rfl : indicator s = e := congrArg Subtype.val hs
  refine isSharp_iff_forall_apply_eq_zero_or_one.mpr fun y ↦ ?_
  have hy : (toKernel Φ hΦ y).real s = Φ (indicator s) y :=
    measureReal_distribution _ (isNormal_dirac_comap Φ hΦ y) s
  rw [← Effect.coe_coe, Channel.coe_mapEffect]
  rcases ((Kernel.isDeterministic_iff_isZeroOneMeasure _).mp h y).zero_one₀ s.2 with h0 | h1 <;>
    simp [← hy, measureReal_def, *]

/-- A normal classical channel is extreme exactly when its Markov kernel is deterministic. -/
lemma isExtreme_iff_isDeterministic {Φ : Channel (measurable X) (measurable Y)}
    (hΦ : Φ.IsNormal) : Φ.IsExtreme ↔ IsDeterministic (toKernel Φ hΦ) :=
  (isExtreme_iff_preservesSharp hΦ).trans
    ⟨isDeterministic_of_preservesSharp hΦ, preservesSharp_of_isDeterministic hΦ⟩

end ProbabilisticTheory.Classical
