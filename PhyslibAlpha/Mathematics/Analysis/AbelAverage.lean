/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.DampedMoment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Abel averages of a moving upper endpoint

## i. Overview

For rate ε > 0 the density ε²t exp(−εt) on the positive ray has survival
function (1 + εt) exp(−εt). Truncating the average at b places its remaining
mass at b. Integration by parts then inserts the survival function into
the original integral. The finite formula allows either endpoint order.

## ii. Key results

- `average_integral` evaluates the truncated average on any compact interval.
- `tendsto_average` recovers an ordinary limit of bounded cutoff data.

## iii. Table of contents

- A. Finite interval
- B. Removing the averaging rate

## iv. References

- Mathlib, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`.
-/

open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace AbelAverage

/-!
## A. Finite interval
-/

/-- Survival function with vanishing linear term at the origin. -/
def damping (ε t : ℝ) : ℂ := exp (-(ε : ℂ) * t) * (1 + (ε : ℂ) * t)

/-- Density for the random endpoint. -/
def weight (ε t : ℝ) : ℂ := (ε : ℂ)^2 * t * exp (-(ε : ℂ) * t)

/-- Truncate the weight to a..b and retain the contribution at b. -/
def average (ε a b : ℝ) (F : ℝ → ℂ) : ℂ :=
  damping ε b * F b + ∫ t in a..b, weight ε t * F t

lemma hasDerivAt_damping (ε t : ℝ) : HasDerivAt (damping ε) (-weight ε t) t := by
  have d := (hasDerivAt_id' t).ofReal_comp
  apply (((d.const_mul (-(ε : ℂ))).cexp.mul
    ((d.const_mul (ε : ℂ)).const_add 1))).congr_deriv
  simp only [weight, ofReal_one]
  ring

/-- Only continuity on the specified interval is required. -/
lemma average_integral (ε a b : ℝ) {g : ℝ → ℂ} (hg : ContinuousOn g (uIcc a b)) :
    average ε a b (fun t => ∫ x in a..t, g x) =
      ∫ t in a..b, damping ε t * g t := by
  have h (t : ℝ) (ht : t ∈ Ioo (min a b) (max a b)) :
      HasDerivAt (fun u => ∫ x in a..u, g x) (g t) t := by
    have hm : uIcc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.mono (uIcc_subset_uIcc_left (mem_Icc_of_Ioo ht))).intervalIntegrable
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg.continuousAt hm)
  have hw : Continuous (weight ε) := by unfold weight; fun_prop
  have hd : Continuous (damping ε) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_damping ε t).continuousAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hd.continuousOn
    (intervalIntegral.continuousOn_primitive_interval' hg.intervalIntegrable left_mem_uIcc)
    (fun t _ => hasDerivAt_damping ε t) h (hw.neg.intervalIntegrable a b) hg.intervalIntegrable]
  simp [average, neg_mul]

/-!
## B. Removing the averaging rate
-/

/-- The Abel average of bounded data with an ordinary limit has that limit.
Rescale by ε so that the dominating weight is independent of the rate. -/
lemma tendsto_average {F : ℝ → ℂ} {L : ℂ} {M : ℝ} (hm : Measurable F)
    (hb : ∀ t : ℝ, 0 < t → ‖F t‖ ≤ M) (hf : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun ε => ∫ t in Ioi 0, weight ε t * F t) (𝓝[>] 0) (𝓝 L) := by
  have hi : IntegrableOn (weight 1) (Ioi 0) ∧ (∫ x in Ioi 0, weight 1 x) = 1 := by
    unfold weight
    simpa using DampedMoment.moment 1 (z := 1) (by simp)
  have h : Tendsto (fun ε : ℝ => ∫ x in Ioi 0, weight 1 x * F (ε⁻¹ * x))
      (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, weight 1 x * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖weight 1 x‖ * M)
      (.of_forall fun ε => ?_) ?_ (hi.1.norm.mul_const M) ?_
    · exact ((show Continuous (weight 1) by unfold weight; fun_prop).measurable.mul
        (hm.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _ (mul_pos (inv_pos.mpr he) hx)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hf.comp (tendsto_inv_nhdsGT_zero.atTop_mul_pos hx tendsto_const_nhds)).const_mul _
  rw [integral_mul_const, hi.2, one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : 0 < ε := he
  rw [← show ε * 0 = 0 by simp, ← integral_comp_mul_left_Ioi'
    (fun x => weight 1 x * F (ε⁻¹ * x)) 0 he', ← integral_smul, mul_zero]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [inv_mul_cancel_left₀ he'.ne', real_smul]
  simp only [weight, ofReal_one, ofReal_mul, neg_mul, one_mul]
  ring

end AbelAverage
