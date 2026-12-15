/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extracting a complex power by finite dilations

## i. Overview

Sample a function at positive multiples of a soft parameter. A weighted
sum kills each power for which the corresponding moment vanishes. Dividing
by the response at a different exponent recovers its complex coefficient.
The background may dominate the signal before the subtraction.

## ii. Key results

- `cancel` removes a polynomial by its moments.
- `step_response` constructs an additional zero of the response.
- `error` bounds the coefficient error at finite scale.
- `recover` passes to the limit for a remainder of strictly higher order.

## iii. Table of contents

- A. Weighted samples and moments
- B. Coefficient and remainder

## iv. References

- Mathlib, `Complex.mul_cpow_ofReal_nonneg` and `Real.rpow_right_inj`.
-/

open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace SoftDifference

/-!
## A. Weighted samples and moments
-/

/-- Pairs of real scale factors and complex weights. Repeated scales are allowed. -/
abbrev Stencil := List (ℝ × ℂ)

/-- All samples remain on the positive real ray. -/
def Positive (L : Stencil) : Prop := ∀ p ∈ L, 0 < p.1

/-- Weighted samples at the indicated multiples of h. -/
def sample (L : Stencil) (f : ℝ → ℂ) (h : ℝ) :=
  (L.map fun p => p.2 * f (p.1 * h)).sum

/-- Mellin response, equal to the ordinary moment for natural exponents. -/
def response (L : Stencil) (z : ℂ) :=
  (L.map fun p => p.2 * (p.1 : ℂ) ^ z).sum

variable {L : Stencil} {h : ℝ} {z : ℂ} {d : ℕ}

lemma sample_add (L : Stencil) (f g : ℝ → ℂ) (h : ℝ) :
    sample L (fun x => f x + g x) h = sample L f h + sample L g h := by
  simp only [sample, mul_add, List.sum_map_add]

lemma power (hl : Positive L) (A z : ℂ) (hh : 0 < h) :
    sample L (fun x => A * (x : ℂ)^z) h = A * (response L z * (h : ℂ)^z) := by
  induction L with
  | nil => simp [sample, response]
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht : Positive l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have e := ih ht
    simp only [sample, response, List.map_cons, List.sum_cons, ofReal_mul,
      mul_cpow_ofReal_nonneg hp.le hh.le] at e ⊢
    rw [e]
    ring

/-- A polynomial background is annihilated term by term. -/
lemma cancel (hl : Positive L) (hm : ∀ j : ℕ, j < d → response L j = 0)
    (b : ℕ → ℂ) (hh : 0 < h) :
    sample L (fun x => ∑ j ∈ Finset.range d, b j * (x : ℂ)^j) h = 0 := by
  induction d with
  | zero => simp [sample]
  | succ d ih =>
    simp only [Finset.sum_range_succ]
    have he := power hl (b d) d hh
    simp only [cpow_natCast, hm d (by omega), zero_mul, mul_zero] at he
    rw [sample_add, ih (fun j hj => hm j (by omega)), he]
    simp

/-- Append a dilation minus a scalar multiple of the previous stencil. -/
def step (q : ℝ) (c : ℂ) (L : Stencil) : Stencil :=
  L.map (fun p => (p.1 * q, p.2)) ++ L.map (fun p => (p.1, -c * p.2))

lemma step_positive (hl : Positive L) {q : ℝ} (hq : 0 < q) (c : ℂ) :
    Positive (step q c L) := by
  intro p hp
  rcases List.mem_append.mp hp with h₁ | h₂
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h₁
    exact mul_pos (hl x hx) hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h₂
  exact hl x hx

lemma step_sample (q : ℝ) (c : ℂ) (L : Stencil) (f : ℝ → ℂ) (h : ℝ) :
    sample (step q c L) f h = sample L f (q * h) - c * sample L f h := by
  simp only [sample, step, List.map_append, List.map_map, Function.comp_def,
    List.sum_append, mul_assoc, sub_eq_add_neg, ← neg_mul, List.sum_map_mul_left]

lemma step_response (hl : Positive L) {q : ℝ} (hq : 0 < q) (c z : ℂ) :
    response (step q c L) z = response L z * ((q : ℂ)^z - c) := by
  have e := step_sample q c L (fun x => (1 : ℂ) * (x : ℂ)^z) 1
  rw [power (step_positive hl hq c) _ _ one_pos, mul_one, power hl _ _ hq,
    power hl _ _ one_pos] at e
  simp only [ofReal_one, one_cpow, mul_one, one_mul] at e
  rw [e]
  ring

/-- Killing a real power of order j preserves every response whose
exponent has a different real part. This excludes aliasing at any frequency. -/
lemma step_response_ne_zero (hl : Positive L) {q : ℝ} (hq : 0 < q) (hne : q ≠ 1)
    {j : ℕ} (hj : z.re ≠ (j : ℝ)) (hz : response L z ≠ 0) :
    response (step q ((q : ℂ)^j) L) z ≠ 0 := by
  rw [step_response hl hq]
  refine mul_ne_zero hz (sub_ne_zero.mpr fun e => hj ?_)
  have he := congrArg norm e
  rw [norm_cpow_eq_rpow_re_of_pos hq, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_pos hq, ← Real.rpow_natCast] at he
  exact (Real.rpow_right_inj hq hne).mp he

/-!
## B. Coefficient and remainder
-/

/-- Coefficient inferred after calibration on the power z. -/
def readout (L : Stencil) (z : ℂ) (f : ℝ → ℂ) (h : ℝ) :=
  sample L f h / (response L z * (h : ℂ)^z)

/-- Absolute amplification of a remainder of real order s. -/
def weight (L : Stencil) (s : ℝ) :=
  (L.map fun p => ‖p.2‖ * p.1^s).sum

/-- The response must be nonzero at the signal exponent. -/
lemma split (hl : Positive L) (hm : ∀ j : ℕ, j < d → response L j = 0)
    (hz : response L z ≠ 0) (b : ℕ → ℂ) (A : ℂ) (R : ℝ → ℂ) (hh : 0 < h) :
    readout L z (fun x => (∑ j ∈ Finset.range d, b j * (x : ℂ)^j) +
      A * (x : ℂ)^z + R x) h = A + readout L z R h := by
  unfold readout
  rw [sample_add, sample_add, cancel hl hm b hh, zero_add, power hl A z hh, add_div,
    mul_div_cancel_right₀ _ (mul_ne_zero hz (cpow_ne_zero_iff.mpr
      (Or.inl (ofReal_ne_zero.mpr hh.ne'))))]

variable {s C : ℝ} {R : ℝ → ℂ}

/-- Finite-scale error, requiring the remainder bound only at sampled points. -/
lemma error (hl : Positive L) (hh : 0 < h)
    (hr : ∀ p ∈ L, ‖R (p.1*h)‖ ≤ C * (p.1*h)^s) :
    ‖readout L z R h‖ ≤ (C * weight L s / ‖response L z‖) * h^(s - z.re) := by
  have hb : ‖sample L R h‖ ≤ C * weight L s * h^s := by
    induction L with
    | nil => simp [sample, weight]
    | cons p l ih =>
      have hp := hl p (by simp)
      have ht := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      simp only [sample, weight, List.map_cons, List.sum_cons] at ht ⊢
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      apply (add_le_add (mul_le_mul_of_nonneg_left (hr p (by simp)) (norm_nonneg _)) ht).trans
      rw [Real.mul_rpow hp.le hh.le]
      exact le_of_eq (by ring)
  rw [readout, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hh, Real.rpow_sub hh]
  apply (div_le_div_of_nonneg_right hb (by positivity)).trans
  exact le_of_eq (by ring)

/-- For a higher-order remainder, calibration recovers the coefficient
even when lower integer powers dominate the original data. -/
lemma recover (hl : Positive L) (hm : ∀ j : ℕ, j < d → response L j = 0)
    (hz : response L z ≠ 0) (b : ℕ → ℂ) (A : ℂ) (hs : z.re < s)
    (hr : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖R x‖ ≤ C * x^s) :
    Tendsto (readout L z (fun x => (∑ j ∈ Finset.range d, b j * (x : ℂ)^j) +
      A * (x : ℂ)^z + R x)) (𝓝[>] 0) (𝓝 A) := by
  have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p ∈ L, ‖R (p.1*h)‖ ≤ C * (p.1*h)^s := by
    clear hm hz
    induction L with
    | nil => simp
    | cons p l ih =>
      have hp := hl p (by simp)
      have ht : Tendsto (fun h => p.1*h) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
            (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul p.1
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos hp hx
      filter_upwards [ht.eventually hr, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
        with x hx htail q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hx
      exact htail q hq'
  have ht := ((Real.continuousAt_rpow_const 0 (s-z.re) (.inr (sub_nonneg.mpr hs.le))).tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (C * weight L s / ‖response L z‖)
  rw [Real.zero_rpow (sub_pos.mpr hs).ne', mul_zero] at ht
  have hlim : Tendsto (readout L z R) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin, he] with x hx hex
    exact error hl hx hex
  have t := hlim.const_add A
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (split hl hm hz b A R hx).symm

end SoftDifference
