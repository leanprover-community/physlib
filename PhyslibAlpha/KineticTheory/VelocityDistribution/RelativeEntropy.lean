/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
/-!

# The relative entropy of velocity distributions

The relative entropy of two velocity distributions of equal density is not negative.

## i. Overview

The relative entropy of the velocity distribution `f` with respect to `g` is `∫ f log (f / g) dv`.
Let `f` be nonnegative and `g` positive, with equal finite densities. The relative entropy is then
not negative. If its integral converges, it vanishes only if the distributions agree at almost every
velocity. Wherever `f` vanishes the product `f log (f / g)` is zero.

Under these conditions the relative entropy is the Kullback-Leibler divergence
`InformationTheory.klDiv` of Mathlib for the measures with the densities `f` and `g`, and the
properties above follow from those of the divergence. Mathlib's divergence is infinite if the
integral diverges. The relative entropy is a real number, which is then zero by convention.

## ii. Key results

- `KineticTheory.VelocityDistribution.relativeEntropy` : The relative entropy.
- `KineticTheory.VelocityDistribution.toReal_klDiv_eq_relativeEntropy` : It is the Kullback-Leibler
  divergence.
- `KineticTheory.VelocityDistribution.relativeEntropy_nonneg` : The relative entropy is not
  negative.
- `KineticTheory.VelocityDistribution.relativeEntropy_eq_zero_iff` : It vanishes only for
  distributions that are equal almost everywhere.

## iii. Table of contents

- A. The relative entropy
- B. The Kullback-Leibler divergence
- C. The sign of the relative entropy

## iv. References

* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition,
  Cambridge University Press, 1970: the integral `∫ f ln f dc`, equation (4.1,2) on page 67.
  [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory InformationTheory

namespace VelocityDistribution

variable {f g : VelocityDistribution}

/-!

## A. The relative entropy

-/

/-- The relative entropy `∫ f log (f / g) dv` of the velocity distribution `f` with respect to
`g`. -/
noncomputable def relativeEntropy (f g : VelocityDistribution) : ℝ :=
  ∫ v, f v * Real.log (f v / g v)

/-!

## B. The Kullback-Leibler divergence

-/

/-- The measure with the density `f` is absolutely continuous with respect to the measure with the
positive density `g`. -/
private lemma withDensity_absolutelyContinuous_withDensity (hg : ∀ v, 0 < g v)
    (hgi : Integrable g) : volume.withDensity (fun v => ENNReal.ofReal (f v)) ≪
      volume.withDensity fun v => ENNReal.ofReal (g v) :=
  (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    hgi.aemeasurable.ennreal_ofReal (.of_forall fun v => (ENNReal.ofReal_pos.mpr (hg v)).ne'))

/-- The logarithm of the Radon-Nikodym derivative of the measures with the densities `f` and `g` is
`log (f / g)`. -/
private lemma llr_withDensity (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) : llr (volume.withDensity fun v => ENNReal.ofReal (f v))
      (volume.withDensity fun v => ENNReal.ofReal (g v))
        =ᵐ[volume.withDensity fun v => ENNReal.ofReal (f v)] fun v => Real.log (f v / g v) := by
  have hq : AEMeasurable (fun v => ENNReal.ofReal (f v / g v)) :=
    (hfi.aemeasurable.div hgi.aemeasurable).ennreal_ofReal
  have hm : volume.withDensity (fun v => ENNReal.ofReal (f v)) =
      (volume.withDensity fun v => ENNReal.ofReal (g v)).withDensity
        fun v => ENNReal.ofReal (f v / g v) := by
    rw [← withDensity_mul₀ hgi.aemeasurable.ennreal_ofReal hq]
    congr 1
    ext v
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hg v).le, mul_div_cancel₀ _ (hg v).ne']
  have : IsFiniteMeasure (volume.withDensity fun v => ENNReal.ofReal (g v)) :=
    isFiniteMeasure_withDensity_ofReal hgi.2
  have h := Measure.rnDeriv_withDensity₀ (volume.withDensity fun v => ENNReal.ofReal (g v))
    (hq.mono_ac (withDensity_absolutelyContinuous _ _))
  rw [← hm] at h
  filter_upwards [withDensity_absolutelyContinuous_withDensity hg hgi h] with v hv
  rw [llr, hv, ENNReal.toReal_ofReal (div_nonneg (hf v) (hg v).le)]

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal density is the Kullback-Leibler divergence of the measures with these densities. -/
lemma toReal_klDiv_eq_relativeEntropy (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g) :
    (klDiv (volume.withDensity fun v => ENNReal.ofReal (f v))
      (volume.withDensity fun v => ENNReal.ofReal (g v))).toReal = relativeEntropy f g := by
  have : IsFiniteMeasure (volume.withDensity fun v => ENNReal.ofReal (f v)) :=
    isFiniteMeasure_withDensity_ofReal hfi.2
  have : IsFiniteMeasure (volume.withDensity fun v => ENNReal.ofReal (g v)) :=
    isFiniteMeasure_withDensity_ofReal hgi.2
  rw [toReal_klDiv_of_measure_eq (withDensity_absolutelyContinuous_withDensity hg hgi),
    integral_congr_ae (llr_withDensity hf hg hfi hgi),
    integral_withDensity_eq_integral_toReal_smul₀ hfi.aemeasurable.ennreal_ofReal (by simp)]
  · simp only [ENNReal.toReal_ofReal (hf _), smul_eq_mul, relativeEntropy]
  · rw [withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf),
      ← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun v => (hg v).le),
      integral_eq_density f, integral_eq_density g, hfg]

/-!

## C. The sign of the relative entropy

-/

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal finite density is not negative. -/
lemma relativeEntropy_nonneg (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g) : 0 ≤ relativeEntropy f g := by
  rw [← toReal_klDiv_eq_relativeEntropy hf hg hfi hgi hfg]
  exact ENNReal.toReal_nonneg

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal finite density vanishes exactly if they are equal at almost every velocity. The
integral of the relative entropy must converge, because a divergent integral is zero by
convention. -/
lemma relativeEntropy_eq_zero_iff (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) :
    relativeEntropy f g = 0 ↔ f =ᵐ[volume] g := by
  have : IsFiniteMeasure (volume.withDensity fun v => ENNReal.ofReal (f v)) :=
    isFiniteMeasure_withDensity_ofReal hfi.2
  have : IsFiniteMeasure (volume.withDensity fun v => ENNReal.ofReal (g v)) :=
    isFiniteMeasure_withDensity_ofReal hgi.2
  have hi : Integrable (llr (volume.withDensity fun v => ENNReal.ofReal (f v))
      (volume.withDensity fun v => ENNReal.ofReal (g v)))
      (volume.withDensity fun v => ENNReal.ofReal (f v)) := by
    rw [integrable_congr (llr_withDensity hf hg hfi hgi),
      integrable_withDensity_iff_integrable_smul₀' hfi.aemeasurable.ennreal_ofReal (by simp)]
    simpa only [ENNReal.toReal_ofReal (hf _), smul_eq_mul] using hl
  rw [← toReal_klDiv_eq_relativeEntropy hf hg hfi hgi hfg, ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_ne_top (withDensity_absolutelyContinuous_withDensity hg hgi) hi),
    klDiv_eq_zero_iff, withDensity_eq_iff hfi.aemeasurable.ennreal_ofReal
      hgi.aemeasurable.ennreal_ofReal hfi.lintegral_lt_top.ne]
  refine Filter.eventually_congr (.of_forall fun v => ?_)
  rw [ENNReal.ofReal_eq_ofReal_iff (hf v) (hg v).le]

end VelocityDistribution

end KineticTheory
