/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Physlib.Mathematics.ForMathlib.Integration.TranslationContinuity
public import Physlib.ProbabilisticTheory.Channel.WeakContinuity
public import Physlib.ProbabilisticTheory.Classical.DensityState
public import Physlib.ProbabilisticTheory.Classical.Reversible

/-!
# Translations of classical systems

Translations move a classical system with a probability density continuously.

## i. Overview

Translating a classical system by `v` moves its configuration from `x` to `v +ᵥ x`. The observable
`f` then reads `f (v +ᵥ x)`. If the system has a probability density then every expectation value
depends continuously on `v`, even for observables that jump such as the indicator of a region.
Motion with constant velocity is the special case of a translation that grows linearly in time.

## ii. Key results

- `ProbabilisticTheory.Classical.translation` : the group of translations as reversible
  transformations.
- `ProbabilisticTheory.Classical.isWeaklyContinuous_translation` : the expectation values of a
  system with a density depend continuously on the translation.
- `ProbabilisticTheory.Classical.isWeaklyContinuous_uniformMotion` : the expectation values of a
  system that moves with constant velocity are continuous in time.

## iii. Table of contents

- A. The group of translations
- B. Continuity for systems with a density

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory

namespace ProbabilisticTheory.Classical

variable {V X : Type*} [AddCommGroup V] [MeasurableSpace X] [AddAction V X]

/-! ## A. The group of translations -/

variable (V X) in
/-- The translation by `v` turns the observable `f` into `x ↦ f (v +ᵥ x)`. -/
noncomputable def translation [MeasurableConstVAdd V X] :
    Multiplicative V →* Reversible (measurable X) (measurable X) where
  toFun v := ofMeasurableEquiv (.vadd v.toAdd)
  map_one' := by
    ext f
    apply DFunLike.ext
    intro x
    exact congrArg f (zero_vadd V x)
  map_mul' v w := by
    ext f
    apply DFunLike.ext
    intro x
    exact congrArg f ((congrArg (· +ᵥ x) (add_comm v.toAdd w.toAdd)).trans
      (add_vadd w.toAdd v.toAdd x))

@[simp]
lemma translation_apply_apply [MeasurableConstVAdd V X] (v : Multiplicative V)
    (f : Observables (measurable X)) (x : X) : translation V X v f x = f (v.toAdd +ᵥ x) := rfl

/-! ## B. Continuity for systems with a density -/

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
  [OpensMeasurableSpace V] [TopologicalSpace X] [R1Space X] [BorelSpace X] [ContinuousVAdd V X]
  (ν : Measure X) [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SigmaFinite ν]
  [VAddInvariantMeasure V X ν]

/-- The expectation values of a classical system with a probability density depend continuously on
its translation. -/
lemma isWeaklyContinuous_translation :
    Channel.IsWeaklyContinuous (densityStates ν)
      fun v : V ↦ (translation V X (.ofAdd v)).toChannel := by
  rintro f _ ⟨μ, _, hμ, rfl⟩
  refine (continuous_integral_vadd_mul (V := V) (measurable_coe f) (exists_abs_le f)
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν))).congr ?_
  intro v
  simp only [mul_comm (f _)]
  exact integral_toReal_rnDeriv_mul hμ

/-- The expectation values of a classical system with a probability density that moves with
constant velocity `v` are continuous in time. -/
lemma isWeaklyContinuous_uniformMotion [Module ℝ V] [ContinuousSMul ℝ V] (v : V) :
    Channel.IsWeaklyContinuous (densityStates ν)
      fun t : ℝ ↦ (translation V X (.ofAdd (t • v))).toChannel :=
  (isWeaklyContinuous_translation ν).comp_continuous (continuous_id.smul continuous_const)

end ProbabilisticTheory.Classical
