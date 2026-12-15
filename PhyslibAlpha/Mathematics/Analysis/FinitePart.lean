/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.DampedMoment
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite parts of Mellin integrals at zero

Separate the lower cutoff correction from the convergent tail.

## i. Overview

For a density `f x = x^(s-1) g(x)`, give the first `N` Taylor coefficients of
`g`, including any zeros. We subtract their weighted sum on `(0,1]` and add
the primitives evaluated at one. The logarithmic primitive vanishes at one.

## ii. Key results

- `cutoff_eq` separates both cutoff errors exactly.
- `tendsto_cutoff` allows independent endpoint limits.
- `tendsto_ray` and `tendsto_laplace` identify the ordinary convergent values.

## iii. Table of contents

- A. Subtractions and endpoint limits

## iv. References

Defined here by integration on either side of the unit scale.
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace FinitePart

/-!
## A. Subtractions and endpoint limits
-/

/-- Primitive of the Mellin density. At resonance the reference scale is one. -/
def primitive (s : ℂ) (x : ℝ) : ℂ :=
  if s = 0 then Real.log x else (x : ℂ)^s / s

/-- Local terms to add to the truncated integral at its lower endpoint. -/
def correction (s : ℂ) (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range N, c k * primitive (s + k) x

/-- Taylor polynomial multiplied by the Mellin weight. -/
def density (s : ℂ) (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range N, c k * (x : ℂ)^(s + k - 1)

/-- The remainder includes the Mellin weight. -/
def remainder (f : ℝ → ℂ) (s : ℂ) (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :=
  f x - density s c N x

/-- Truncated integral with the local correction. -/
def cutoff (f : ℝ → ℂ) (s : ℂ) (c : ℕ → ℂ) (N : ℕ) (a b : ℝ) :=
  (∫ x in a..b, f x) + correction s c N a

/-- Finite part, expressed in terms of ordinary integrals. -/
def value (f : ℝ → ℂ) (s : ℂ) (c : ℕ → ℂ) (N : ℕ) :=
  (∫ x in (0 : ℝ)..1, remainder f s c N x) + correction s c N 1 +
    ∫ x in Ioi (1 : ℝ), f x

variable {f : ℝ → ℂ} {s : ℂ} {c : ℕ → ℂ} {N : ℕ}

lemma hasDerivAt_primitive (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive s) ((x : ℂ)^(s - 1)) x := by
  by_cases hs : s = 0
  · subst s
    unfold primitive
    simpa [cpow_neg] using (Real.hasDerivAt_log hx.ne').ofReal_comp
  · unfold primitive
    simp only [hs, ↓reduceIte]
    apply ((hasDerivAt_ofReal_cpow_const hx.ne' hs).div_const s).congr_deriv
    field_simp

lemma hasDerivAt_correction (s : ℂ) (c : ℕ → ℂ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (correction s c N) (density s c N x) x :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_primitive (s + k) hx).const_mul (c k)

lemma continuousOn_density (s : ℂ) (c : ℕ → ℂ) (N : ℕ) :
    ContinuousOn (density s c N) (Ioi 0) := by
  apply continuousOn_finsetSum
  intro k _ x hx
  exact (continuousAt_const.mul (continuous_ofReal.continuousAt.cpow continuousAt_const
    (mem_slitPlane_iff.mpr (.inl hx)))).continuousWithinAt

/-- The lower cutoff error is exactly the missing integral of the remainder. -/
lemma cutoff_eq (hr : IntervalIntegrable (remainder f s c N) volume 0 1)
    (ht : IntegrableOn f (Ioi 1)) {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : 1 ≤ b) :
    cutoff f s c N a b =
      ((∫ x in (0 : ℝ)..1, remainder f s c N x) -
        (∫ x in (0 : ℝ)..a, remainder f s c N x)) +
      correction s c N 1 + ∫ x in (1 : ℝ)..b, f x := by
  have hp : uIcc a 1 ⊆ Ioi 0 := by
    rw [uIcc_of_le ha.2]
    exact fun _ hx => ha.1.trans_le hx.1
  have hd : IntervalIntegrable (density s c N) volume a 1 :=
    ((continuousOn_density s c N).mono hp).intervalIntegrable
  have ed := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_correction s c N (hp hx)) hd
  have hr₀ : IntervalIntegrable (remainder f s c N) volume 0 a := hr.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le ha.1.le]
    exact Icc_subset_Icc le_rfl ha.2)
  have hr₁ := hr₀.symm.trans hr
  have hf : IntervalIntegrable f volume a 1 := by
    simpa [remainder, Pi.add_def] using hr₁.add hd
  have hf' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (ht.mono_set Ioc_subset_Ioi_self)
  rw [cutoff, ← intervalIntegral.integral_add_adjacent_intervals hf hf',
    ← intervalIntegral.integral_add_adjacent_intervals hr₀ hr₁]
  unfold remainder
  rw [intervalIntegral.integral_sub hf hd, ed]
  ring

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}

private lemma lower_limit (hr : IntervalIntegrable f volume 0 1) :
    Tendsto (fun r : ℝ => ∫ x in (0 : ℝ)..r, f x) (𝓝[>] 0) (𝓝 0) := by
  have h := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0)
    (b₁ := 0) (b₂ := 1) (a := 0) (μ := volume) (f := f)
    (measure_singleton 0) (by simpa using hr)).tendsto
  rw [intervalIntegral.integral_same] at h
  exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))

/-- Any pair of cutoffs approaching zero from above and infinity gives the same value. -/
lemma tendsto_cutoff (hr : IntervalIntegrable (remainder f s c N) volume 0 1)
    (ht : IntegrableOn f (Ioi 1)) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => cutoff f s c N (a n) (b n)) l (𝓝 (value f s c N)) := by
  have h := ((((lower_limit hr).comp ha).const_sub
    (∫ x in (0 : ℝ)..1, remainder f s c N x)).add_const (correction s c N 1)).add
    (intervalIntegral_tendsto_integral_Ioi 1 ht hb)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with n hn an bn using (cutoff_eq hr ht ⟨hn, le_of_lt an⟩ bn).symm

/-- Ordinary improper integration with both cutoffs varying. -/
lemma tendsto_integral (hf : IntegrableOn f (Ioi 0))
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => ∫ x in a n..b n, f x) l (𝓝 (DampedMoment.ray f)) := by
  have hi (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) : IntervalIntegrable f volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (hf.mono_set fun _ h => hx.trans_lt h.1)
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hf hb).sub
    ((lower_limit (hi 0 1 le_rfl zero_le_one)).comp ha)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with n hn an bn
  have hp := (mem_Ioi.mp hn).le
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl hp)
    (hi _ _ hp ((le_of_lt an).trans bn)), add_sub_cancel_left]

omit [l.IsCountablyGenerated] in
/-- All corrections vanish in the open half-plane of positive real part. -/
lemma tendsto_correction (hs : 0 < s.re) (c : ℕ → ℂ) (N : ℕ)
    (ha : Tendsto a l (𝓝[>] 0)) :
    Tendsto (fun n => correction s c N (a n)) l (𝓝 0) := by
  have h (k : ℕ) (_ : k ∈ Finset.range N) :
      Tendsto (fun n => c k * primitive (s + k) (a n)) l (𝓝 0) := by
    have hk : 0 < (s + k).re := by simp; positivity
    have hn : s + (k : ℂ) ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hk.ne')
    have ht : Tendsto (fun n => (a n : ℂ)) l (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuous_ofReal.tendsto 0).comp (ha.mono_right nhdsWithin_le_nhds)
    have hw := (continuousAt_cpow_const_of_re_pos (z := 0) (.inl (by simp)) hk).tendsto
    simpa [primitive, hn, zero_cpow hn, Function.comp_def] using
      (((hw.comp ht).div_const (s + k)).const_mul (c k))
  simpa [correction] using tendsto_finsetSum (Finset.range N) h

/-- The finite-part prescription agrees with ordinary integration in the convergence domain. -/
lemma tendsto_ray (hf : IntegrableOn f (Ioi 0)) (hs : 0 < s.re) (c : ℕ → ℂ) (N : ℕ)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => cutoff f s c N (a n) (b n)) l (𝓝 (DampedMoment.ray f)) := by
  simpa [cutoff] using (tendsto_integral hf ha hb).add (tendsto_correction hs c N ha)

/-- The convergent Laplace moment retains its Gamma value for every truncation order. -/
lemma tendsto_laplace {z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) (c : ℕ → ℂ) (N : ℕ)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => cutoff (DampedMoment.kernel s z) s c N (a n) (b n)) l
      (𝓝 (z^(-s) * Gamma s)) := by
  rw [← DampedMoment.laplace hs hz]
  exact tendsto_ray (DampedMoment.integrableOn_kernel hs hz) hs c N ha hb

/-- On the positive half-plane the ordinary ray integral is independent of every
coefficient used in the finite-part representation. -/
lemma value_eq_ray {f : ℝ → ℂ} {s : ℂ} (hf : IntegrableOn f (Ioi 0)) (hs : 0 < s.re)
    (c : ℕ → ℂ) (N : ℕ) : value f s c N = DampedMoment.ray f := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hf.mono_set Ioc_subset_Ioi_self)
  have hd : IntervalIntegrable (density s c N) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    unfold density IntegrableOn
    apply integrable_finsetSum
    intro k _
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_cpow'
    simp only [sub_re, add_re, natCast_re, one_re, neg_lt_sub_iff_lt_add, lt_add_iff_pos_right]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝[>] 0) := tendsto_fst
  have hr : IntervalIntegrable (remainder f s c N) volume 0 1 := hi.sub hd
  exact tendsto_nhds_unique
    (tendsto_cutoff hr (hf.mono_set (Ioi_subset_Ioi zero_le_one)) ha tendsto_snd)
    (tendsto_ray hf hs c N ha tendsto_snd)

/-- Direct evaluation of the subtracted representation in its convergence domain. -/
lemma value_laplace {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) (c : ℕ → ℂ) (N : ℕ) :
    value (DampedMoment.kernel s z) s c N = z^(-s) * Gamma s :=
  (value_eq_ray (DampedMoment.integrableOn_kernel hs hz) hs c N).trans
    (DampedMoment.laplace hs hz)

end FinitePart
