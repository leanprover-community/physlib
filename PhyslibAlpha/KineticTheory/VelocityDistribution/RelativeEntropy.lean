/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
/-!

# The relative entropy of velocity distributions

The relative entropy of two velocity distributions of equal density is not negative.

## i. Overview

The relative entropy of the velocity distribution `f` with respect to `g` is `∫ f log (f / g) dv`.
Let `f` be nonnegative and `g` positive, with equal densities, and let the integrals converge. The
relative entropy is then not negative, and it vanishes only if the distributions agree at almost
every velocity.

Wherever `f` vanishes the product `f log (f / g)` is zero. The relative entropy is the
Kullback-Leibler divergence of probability theory, here for distributions that are normalized to
the particle density.

## ii. Key results

- `KineticTheory.VelocityDistribution.relativeEntropy` : The relative entropy.
- `KineticTheory.VelocityDistribution.relativeEntropy_nonneg` : The relative entropy is not
  negative.
- `KineticTheory.VelocityDistribution.relativeEntropy_eq_zero_iff` : It vanishes only for
  distributions that are equal almost everywhere.

## iii. Table of contents

- A. The relative entropy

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

/-- The relative entropy density `b klFun (a / b)` is `a log (a / b) + b - a`. -/
private lemma mul_klFun_div {a b : ℝ} (hb : 0 < b) :
    b * klFun (a / b) = a * Real.log (a / b) + b - a := by
  rw [klFun_apply]
  field_simp

/-- For distributions of equal density the relative entropy is the integral of a nonnegative
function. -/
lemma relativeEntropy_eq_integral_klFun (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) :
    relativeEntropy f g = ∫ v, g v * klFun (f v / g v) := by
  simp only [mul_klFun_div (hg _)]
  rw [integral_sub (by exact hl.add hgi) hfi, integral_add hl hgi, integral_eq_density f,
    integral_eq_density g, hfg, add_sub_cancel_right, relativeEntropy]

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal density is not negative, if the integrals converge. -/
lemma relativeEntropy_nonneg (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) : 0 ≤ relativeEntropy f g := by
  rw [relativeEntropy_eq_integral_klFun hg hfi hgi hfg hl]
  exact integral_nonneg fun v =>
    mul_nonneg (hg v).le (klFun_nonneg (div_nonneg (hf v) (hg v).le))

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal density vanishes exactly if they are equal at almost every velocity. The integrals must
converge. The condition `0 < g v` cannot be omitted, because the integrand is zero by convention
where `g` vanishes. -/
lemma relativeEntropy_eq_zero_iff (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) :
    relativeEntropy f g = 0 ↔ f =ᵐ[volume] g := by
  have hint : Integrable fun v => g v * klFun (f v / g v) := by
    simp only [mul_klFun_div (hg _)]
    exact (hl.add hgi).sub hfi
  rw [relativeEntropy_eq_integral_klFun hg hfi hgi hfg hl, integral_eq_zero_iff_of_nonneg
    (fun v => mul_nonneg (hg v).le (klFun_nonneg (div_nonneg (hf v) (hg v).le))) hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun v => ?_)
  rw [Pi.zero_apply, mul_eq_zero, or_iff_right (hg v).ne',
    klFun_eq_zero_iff (div_nonneg (hf v) (hg v).le), div_eq_one_iff_eq (hg v).ne']

end VelocityDistribution

end KineticTheory
