/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Effect
public import Physlib.ProbabilisticTheory.Classical.NormalState
public import Mathlib.Probability.Kernel.MeasurableIntegral

import Mathlib.Algebra.Algebra.Bilinear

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

## ii. Key results

- `ProbabilisticTheory.Classical.ofKernel` : the channel of a Markov kernel.
- `ProbabilisticTheory.Classical.toKernel` : the Markov kernel of a normal channel.
- `ProbabilisticTheory.Classical.kernelEquiv` : normal channels are Markov kernels.

- `ProbabilisticTheory.Classical.isExtreme_iff_preservesSharp` : a normal classical channel is
  extreme exactly when it preserves sharp effects.

## iii. Table of contents

- A. Channels of Markov kernels
- B. Markov kernels of normal channels
- C. Normal channels are Markov kernels
- D. Extreme channels preserve sharp effects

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
lemma isNormal_ofKernel : (ofKernel κ).IsNormal := by
  intro f g hf hg
  apply isLUB_range_of_apply
  intro x
  exact isNormal_ofDistribution (κ x) f g hf hg

/-! ## B. Markov kernels of normal channels -/

variable (K : Channel (measurable X) (measurable Y)) (hK : K.IsNormal)

include hK in
/-- A normal channel turns each Dirac state into a normal state. -/
lemma isNormal_dirac_comap (x : Y) : ((dirac _ x).comap K).IsNormal :=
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
noncomputable def kernelEquiv : {K : Channel (measurable X) (measurable Y) // K.IsNormal} ≃
    {κ : Kernel Y X // IsMarkovKernel κ} where
  toFun K := ⟨toKernel K.1 K.2, inferInstance⟩
  invFun κ := have := κ.2; ⟨ofKernel κ.1, isNormal_ofKernel κ.1⟩
  left_inv K := Subtype.ext (ofKernel_toKernel K.1 K.2)
  right_inv κ := have := κ.2; Subtype.ext (toKernel_ofKernel κ.1)

/-! ## D. Extreme channels preserve sharp effects

A normal classical channel is extreme exactly when it preserves sharp effects.
A sharp classical effect is the indicator of an event.

-/

/-- An extreme classical channel preserves sharp effects. -/
lemma preservesSharp_of_isExtreme {Φ : Channel (measurable X) (measurable Y)} (h : Φ.IsExtreme) :
    Φ.PreservesSharp := by
  intro e he
  have hm := mix_reweight (LinearMap.mul ℝ (Observables (measurable X)))
    (LinearMap.mul ℝ (Observables (measurable Y))) (fun _ _ => mul_nonneg)
    (fun _ _ => mul_nonneg) mul_one mul_one one_mul one_mul Φ e
  have hr := isExtreme_iff_forall_mix_eq.mp h _ _ _ (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num) hm
  have he2 : IsIdempotentElem (e : Observables (measurable X)) :=
    Subtype.ext ((isSharp_iff_isStarProjection e).mp he).isIdempotentElem
  have hΦ : IsIdempotentElem (Φ e) := by
    have := DFunLike.congr_fun hr (e : Observables (measurable X))
    change Φ ((e : Observables (measurable X)) * e) + Φ (complement e) * Φ e = Φ e at this
    rwa [he2.eq, coe_complement, map_sub, map_one, add_eq_left, sub_mul, one_mul,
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
