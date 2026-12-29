/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.CountablySeparated
public import Physlib.ProbabilisticTheory.Classical.NormalChannel

/-!
# Koopman channels

A deterministic change of the configuration acts on observables by composition.

## i. Overview

A measurable map `φ` sends the configuration `y` of one system to the configuration `φ y` of
another. An observable `f` of the second system then reads `f (φ y)`, so `φ` gives the channel
`f ↦ f ∘ φ`. This is the Koopman channel of `φ`. It is the channel of the deterministic Markov
kernel of `φ`.

The Koopman channels are exactly the extreme normal channels.

## ii. Key results

- `ProbabilisticTheory.Classical.koopman` : the channel `f ↦ f ∘ φ` of a measurable map `φ`.
- `ProbabilisticTheory.Classical.ofKernel_deterministic` : it is the channel of the deterministic
  Markov kernel of `φ`.
- `ProbabilisticTheory.Classical.ofDistribution_comap_koopman` : it moves a probability distribution
  to its image under `φ`.
- `ProbabilisticTheory.Classical.isExtreme_koopman` : a Koopman channel is extreme.
- `ProbabilisticTheory.Classical.exists_eq_koopman` : an extreme normal channel is a Koopman
  channel.
- `ProbabilisticTheory.Classical.koopmanEquiv` : the Koopman channels are the extreme normal
  channels.

## iii. Table of contents

- A. Koopman channels
- B. Extreme channels are Koopman channels

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## A. Koopman channels -/

/-- The Koopman channel of a measurable map `φ` of configurations turns `f` into `f ∘ φ`. -/
noncomputable def koopman (φ : Y → X) (hφ : Measurable φ) : Channel (measurable X) (measurable Y) :=
  .ofLinearMap
    { toFun f := ofFun (f ∘ φ) ((measurable_coe f).comp hφ)
        (by
          obtain ⟨C, hC⟩ := exists_abs_le f
          use C
          intro x
          exact hC (φ x))
      map_add' _ _ := DFunLike.coe_injective rfl
      map_smul' c f := by
        apply DFunLike.ext
        intro x
        simp only [RingHom.id_apply, coe_ofFun, Function.comp_apply, smul_apply] }
    (by
      intro f hf
      rw [le_def]
      intro x
      exact le_def.mp hf (φ x))
    (DFunLike.coe_injective rfl)

@[simp]
lemma coe_koopman (φ : Y → X) (hφ : Measurable φ) (f : Observables (measurable X)) :
    ⇑(koopman φ hφ f) = f ∘ φ := rfl

/-- The Koopman channel of `φ` is the channel of the deterministic Markov kernel of `φ`. -/
lemma ofKernel_deterministic (φ : Y → X) (hφ : Measurable φ) :
    ofKernel (Kernel.deterministic φ hφ) = koopman φ hφ := by
  ext f
  apply DFunLike.ext
  intro x
  rw [ofKernel_apply, Kernel.deterministic_apply,
    integral_dirac' _ _ (measurable_coe f).stronglyMeasurable, coe_koopman, Function.comp_apply]

/-- When every configuration `y` moves to `φ y`, a probability distribution `μ` moves to its image
under `φ`. Both give the average `∫ f (φ y) dμ(y)`. -/
lemma ofDistribution_comap_koopman (φ : Y → X) (hφ : Measurable φ) (μ : Measure Y)
    [IsProbabilityMeasure μ] :
    (ofDistribution μ).comap (koopman φ hφ) = ofDistribution (μ.map φ) := by
  simp only [← ofKernel_deterministic, ofDistribution_comap_ofKernel,
    Measure.deterministic_comp_eq_map hφ]

/-! ## B. Extreme channels are Koopman channels -/

/-- A Koopman channel is normal. -/
lemma isNormal_koopman (φ : Y → X) (hφ : Measurable φ) : (koopman φ hφ).IsNormal :=
  ofKernel_deterministic φ hφ ▸ isNormal_ofKernel _

/-- The Markov kernel of the Koopman channel of `φ` moves each configuration `y` to `φ y`. -/
lemma toKernel_koopman (φ : Y → X) (hφ : Measurable φ) :
    toKernel (koopman φ hφ) (isNormal_koopman φ hφ) = Kernel.deterministic φ hφ := by
  ext y s hs
  rw [toKernel_apply _ _ ⟨s, hs⟩, Kernel.deterministic_apply' hφ _ hs]
  by_cases h : φ y ∈ s <;> simp [h]

/-- A deterministic change of configuration is not a mixture of other channels. -/
lemma isExtreme_koopman (φ : Y → X) (hφ : Measurable φ) : (koopman φ hφ).IsExtreme := by
  rw [isExtreme_iff_isDeterministic (isNormal_koopman φ hφ), toKernel_koopman]
  infer_instance

variable [MeasurableSpace.CountablySeparated X]

/-- Different changes of configuration give different Koopman channels. -/
lemma koopman_inj {φ ψ : Y → X} (hφ : Measurable φ) (hψ : Measurable ψ) :
    koopman φ hφ = koopman ψ hψ ↔ φ = ψ := by
  constructor
  · intro h
    refine funext fun y ↦ MeasurableSpace.separatesPoints_def fun s hs hy ↦ ?_
    have := DFunLike.congr_fun (DFunLike.congr_fun h
      (indicator ⟨s, hs⟩ : Observables (measurable X))) y
    by_contra hn
    simp [hy, hn] at this
  · rintro rfl
    rfl

/-- Every extreme normal channel is the Koopman channel of a measurable map. -/
lemma exists_eq_koopman {Φ : Channel (measurable X) (measurable Y)} (hΦ : Φ.IsNormal)
    (he : Φ.IsExtreme) :
    ∃ (φ : Y → X) (hφ : Measurable φ), Φ = koopman φ hφ := by
  have := (isExtreme_iff_isDeterministic hΦ).mp he
  choose φ hφ using fun y ↦
    IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated (μ := toKernel Φ hΦ y)
  have hm : Measurable φ := by
    intro s hs
    convert (toKernel Φ hΦ).measurable_coe hs (measurableSet_singleton 1) using 1
    ext y
    simp [hφ, Measure.dirac_apply' _ hs, Set.indicator_eq_one_iff_mem]
  refine ⟨φ, hm, ?_⟩
  rw [← ofKernel_deterministic, ← ofKernel_toKernel Φ hΦ]
  congr 1
  exact Kernel.ext fun y ↦ (hφ y).trans (Kernel.deterministic_apply hm y).symm

/-- The Koopman channels of measurable maps are exactly the extreme normal channels. -/
noncomputable def koopmanEquiv :
    {φ : Y → X // Measurable φ} ≃
      {Φ : Channel (measurable X) (measurable Y) // Φ.IsNormal ∧ Φ.IsExtreme} :=
  .ofBijective (fun φ ↦ ⟨koopman φ.1 φ.2, isNormal_koopman φ.1 φ.2, isExtreme_koopman φ.1 φ.2⟩)
    ⟨fun φ ψ h ↦ Subtype.ext ((koopman_inj φ.2 ψ.2).mp (congrArg Subtype.val h)), fun Φ ↦
      let ⟨φ, hφ, h⟩ := exists_eq_koopman Φ.2.1 Φ.2.2
      ⟨⟨φ, hφ⟩, Subtype.ext h.symm⟩⟩

@[simp]
lemma coe_koopmanEquiv_apply (φ : {φ : Y → X // Measurable φ}) :
    (koopmanEquiv φ : Channel (measurable X) (measurable Y)) = koopman φ.1 φ.2 := rfl

end ProbabilisticTheory.Classical
