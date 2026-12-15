/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.FinitePart

/-!
# Taylor error in a finite-part integral

Control the endpoint error by a Taylor bound on the regular factor.

## i. Overview

For a Taylor error bounded by `C x^N`, the omitted interval costs at most
`C a^(Re s + N) / (Re s + N)`. Only the weighted remainder must be integrable.

## ii. Key results

- `TaylorBound.integrable` gives local integrability after subtraction.
- `TaylorBound.error` bounds the part lost at the lower cutoff.
- `TaylorBound.tendsto` gives the cutoff limit.

## iii. Table of contents

- A. Weighted Taylor remainders

## iv. References

Uses the subtraction convention of `FinitePart`.
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace FinitePart

/-!
## A. Weighted Taylor remainders
-/

/-- Multiply the regular factor by its Mellin weight. -/
def weighted (s : ℂ) (g : ℝ → ℂ) (x : ℝ) := (x : ℂ)^(s - 1) * g x

variable {g : ℝ → ℂ} {s : ℂ} {c : ℕ → ℂ} {N : ℕ} {C : ℝ}

/-- A Taylor bound for the regular factor on the unit interval. -/
def TaylorBound (g : ℝ → ℂ) (c : ℕ → ℂ) (N : ℕ) (C : ℝ) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x - ∑ k ∈ Finset.range N, c k * (x : ℂ)^k‖ ≤ C * x^N

lemma TaylorBound.norm_remainder (h : TaylorBound g c N C) (s : ℂ)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖remainder (weighted s g) s c N x‖ ≤ C * x^(s.re + N - 1) := by
  have he : density s c N x = (x : ℂ)^(s - 1) *
      ∑ k ∈ Finset.range N, c k * (x : ℂ)^k := by
    rw [density, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show s + k - 1 = s - 1 + k by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne'), cpow_natCast]
    ring
  rw [remainder, he, weighted, ← mul_sub, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1]
  apply (mul_le_mul_of_nonneg_left (h x hx) (Real.rpow_nonneg hx.1.le _)).trans
  rw [sub_re, one_re, show s.re + N - 1 = s.re - 1 + N by ring,
    Real.rpow_add hx.1, Real.rpow_natCast]
  exact le_of_eq (by ring)

/-- The order condition ensures local integrability after subtraction. -/
lemma TaylorBound.integrable (h : TaylorBound g c N C) (hg : ContinuousOn g (Ioc 0 1))
    (hs : 0 < s.re + N) : IntervalIntegrable (remainder (weighted s g) s c N) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hw : ContinuousOn (weighted s g) (Ioc 0 1) := by
    apply ContinuousOn.mul _ hg
    intro x hx
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inl hx.1))).continuousWithinAt
  have hr := hw.sub ((continuousOn_density s c N).mono Ioc_subset_Ioi_self)
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := s.re + N - 1) (by linarith)).const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
  apply hi.mono' (hr.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using h.norm_remainder s hx

/-- Error from the lower endpoint alone, with the upper cutoff held fixed. -/
lemma TaylorBound.error (h : TaylorBound g c N C) (hg : ContinuousOn g (Ioc 0 1))
    (hs : 0 < s.re + N) (ht : IntegrableOn (weighted s g) (Ioi 1))
    {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : 1 ≤ b) :
    ‖cutoff (weighted s g) s c N a b -
      ((∫ x in (0 : ℝ)..1, remainder (weighted s g) s c N x) + correction s c N 1 +
        ∫ x in (1 : ℝ)..b, weighted s g x)‖ ≤ C * a^(s.re + N) / (s.re + N) := by
  rw [cutoff_eq (h.integrable hg hs) ht ha hb, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (r := s.re + N - 1) (by linarith)).const_mul C
  apply (intervalIntegral.norm_integral_le_of_norm_le ha.1.le
    (.of_forall fun x hx => h.norm_remainder s ⟨hx.1, hx.2.trans ha.2⟩) hi).trans
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hs.ne', sub_zero, mul_div_assoc]

/-- Existence of the finite part from an unweighted Taylor estimate. -/
lemma TaylorBound.tendsto (h : TaylorBound g c N C) (hg : ContinuousOn g (Ioc 0 1))
    (hs : 0 < s.re + N) (ht : IntegrableOn (weighted s g) (Ioi 1))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => cutoff (weighted s g) s c N (a n) (b n)) l
      (𝓝 (value (weighted s g) s c N)) :=
  tendsto_cutoff (h.integrable hg hs) ht ha hb

end FinitePart
