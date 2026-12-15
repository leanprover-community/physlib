/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Decay of a derivative at negative infinity

## i. Overview

For a curve in a real normed space, control the derivative at the left
endpoint of a unit interval by the endpoint values and the acceleration.
Only differentiability sufficiently far to the left is needed.

## ii. Key results

- `tendsto_zero_atBot` transfers decay of a curve and its second derivative
  to the first derivative.

## iii. Table of contents

- A. Unit interval estimate and limit

## iv. References

- Mathlib, `norm_image_sub_le_of_norm_deriv_le_segment'`.
-/

open Set Filter
open scoped Topology
public section
namespace AsymptoticDerivative

/-!
## A. Unit interval estimate and limit
-/

/-- If a curve and its acceleration vanish at negative infinity, so does
its velocity. Differentiate `f t + (x + 1 - t) • df t` on `[x, x + 1]`. -/
lemma tendsto_zero_atBot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f df ddf : ℝ → E} (d : ∀ᶠ t in atBot, HasDerivAt f (df t) t)
    (dd : ∀ᶠ t in atBot, HasDerivAt df (ddf t) t)
    (hf : Tendsto f atBot (𝓝 0)) (hdd : Tendsto ddf atBot (𝓝 0)) :
    Tendsto df atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε / 3 := by positivity
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hf _ h).and
    ((Metric.tendsto_nhds.mp hdd _ h).and (d.and dd)))
  simp only [dist_zero_right] at ha ⊢
  filter_upwards [eventually_le_atBot (a - 1)] with x hx
  have lt : x + 1 ≤ a := by linarith
  let g := fun t : ℝ => f t + (x + 1 - t) • df t
  let dg := fun t : ℝ => (x + 1 - t) • ddf t
  have hdg (t : ℝ) (ht : t ∈ Icc x (x + 1)) :
      HasDerivWithinAt g (dg t) (Icc x (x + 1)) t := by
    obtain ⟨h₁, h₂⟩ := (ha t (ht.2.trans lt)).2.2
    apply HasDerivAt.hasDerivWithinAt
    apply (h₁.add (((hasDerivAt_id' t).const_sub (x + 1)).smul h₂)).congr_deriv
    simp [dg, add_comm]
  have b (t : ℝ) (ht : t ∈ Ico x (x + 1)) : ‖dg t‖ ≤ ε / 3 := by
    have u : ‖x + 1 - t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
      linarith [ht.1]
    unfold dg
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (ha t (ht.2.le.trans lt)).2.1.le
  have m := norm_image_sub_le_of_norm_deriv_le_segment' hdg b (x + 1)
    (right_mem_Icc.mpr (by linarith))
  simp [g] at m
  have w := norm_sub_le (f (x + 1) - f x) (f (x + 1) - (f x + df x))
  rw [show f (x + 1) - f x - (f (x + 1) - (f x + df x)) = df x by abel] at w
  linarith [norm_sub_le (f (x + 1)) (f x), (ha (x + 1) lt).1, (ha x (by linarith)).1]

end AsymptoticDerivative
