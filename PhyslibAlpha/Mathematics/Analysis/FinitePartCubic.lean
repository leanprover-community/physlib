/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.FinitePart

/-!
# Finite part of a cubic Laplace moment

Evaluate the regulated integral for a cubic polynomial times an exponential.

## i. Overview

The linear term in the polynomial cancels the linear term of the exponential.
Integration by parts therefore moves the Mellin exponent up by two in one
step, even at `s = -1`. The formula `tendsto_cubic` applies to `Re s > -2`,
excluding the logarithmic resonance at zero.

## ii. Key results

- `norm_exp_linear_sub_one` bounds the exponential remainder.
- `tendsto_cubic` evaluates the corrected integral in terms of the Gamma function.

## iii. Table of contents

- A. Cancellation and the cubic moment

## iv. References

The proof uses the complex Laplace integral from `DampedMoment`.
-/

open Complex Filter Set MeasureTheory DampedMoment
open scoped Topology
@[expose] public noncomputable section
namespace FinitePart

/-!
## A. Cancellation and the cubic moment
-/

private def boundary (s : ℂ) (z : ℂ) (x : ℝ) :=
  (x:ℂ)^s * (Complex.exp (-(z*x))*(1+z*x))
private def basic (s : ℂ) (z : ℂ) (x : ℝ) := kernel s z x * (1+z*x)

lemma norm_exp_linear_sub_one (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖Complex.exp (-v)*(1+v)-1‖ ≤ 3*‖v‖^2 := by
  have he := norm_exp_sub_one_sub_id_le (x := -v) (by simpa)
  have hf := norm_exp_sub_one_le (x := -v) (by simpa)
  rw [norm_neg] at he hf
  rw [show Complex.exp (-v)*(1+v)-1 =
    (Complex.exp (-v)-1- -v)+(Complex.exp (-v)-1)*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right hf (norm_nonneg v)]

private lemma small {s : ℂ} (hs : 0 < (s + 2).re) (z : ℂ) :
    Tendsto (fun x : ℝ => boundary s z x - (x:ℂ)^s) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun u : ℝ => u^(s.re + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < s.re + 2 := by simpa using hs
    simpa [Real.zero_rpow hp.ne'] using
      ((Real.continuousAt_rpow_const 0 (s.re + 2) (.inr hp.le)).continuousWithinAt
        (s := Ioi 0)).tendsto
  have h := ht.mul_const (3*‖z‖^2)
  rw [zero_mul] at h
  have hn : Tendsto (fun x : ℝ => ‖z*(x:ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).const_mul z).norm.tendsto
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds one_pos)] with x hx hv
  have hp := mem_Ioi.mp hx
  unfold boundary
  rw [← mul_one ((x:ℂ)^s),mul_assoc,one_mul,← mul_sub,norm_mul,norm_cpow_eq_rpow_re_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (norm_exp_linear_sub_one _ (le_of_lt hv))
    (Real.rpow_nonneg hp.le _)).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow,← mul_assoc 3,
    mul_left_comm,← Real.rpow_natCast (n := 2) (x := x),← Real.rpow_add hp]
  norm_num [mul_comm]

private lemma big (s : ℂ) {z : ℂ} (hz : 0 < z.re) : Tendsto (boundary s z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re _ hz).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re+1) _ hz).mul_const ‖z‖)
  rw [zero_mul,add_zero] at h
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold boundary
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (norm_nonneg _)) (norm_nonneg _)).trans
  rw [norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,
    norm_one,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hx,Real.rpow_add hx,Real.rpow_one]
  simp only [mul_zero,sub_zero,neg_mul]
  exact le_of_eq (by ring)

private lemma boundary_deriv {s : ℂ} (hs : s ≠ 0) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundary s z) (s * basic s z x - z^2*kernel (s+2) z x) x := by
  have dx : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have h := dx.const_mul z
  apply ((hasDerivAt_ofReal_cpow_const hx.ne' hs).mul
    (h.neg.cexp.mul (h.const_add 1))).congr_deriv
  have hn := ofReal_ne_zero.mpr hx.ne'
  simp only [basic,kernel,Pi.neg_apply,Pi.mul_apply]
  rw [cpow_sub _ _ hn,cpow_one,show s+2-1=s+1 by ring,cpow_add _ _ hn,cpow_one]
  field_simp
  ring

/-- A Laplace kernel with polynomial weight in the dimensionless variable. -/
def polynomialKernel (s : ℂ) (p : ℂ → ℂ) (z : ℂ) (x : ℝ) := kernel s z x * p (z*x)

/-- Only the constant term contributes to the lower correction. -/
def cubicCutoff (s : ℂ) (p : ℂ → ℂ) (z : ℂ) (a b : ℝ) :=
  cutoff (polynomialKernel s p z) s (fun _ => 1) 1 a b

private lemma split_cubic {s : ℂ} (hs : s ≠ 0) (p : ℂ → ℂ) (A B z : ℂ)
    (hp : ∀ t, p t = 1+t+A*t^2+B*t^3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    cubicCutoff s p z a b =
    (boundary s z b - (boundary s z a - (a:ℂ)^s) +
      z^2*(∫ x in a..b, kernel (s+2) z x))/s
    + A*z^2*(∫ x in a..b, kernel (s+2) z x) + B*z^3*(∫ x in a..b, kernel (s+2+1) z x) := by
  have pos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x :=
    ha.trans_le ((uIcc_of_le hab ▸ hx : x ∈ Icc a b).1)
  have im (y : ℂ) : IntervalIntegrable (kernel y z) volume a b :=
    ((continuousOn_kernel y z).mono (fun _ hx => pos _ hx)).intervalIntegrable
  have ib : IntervalIntegrable (basic s z) volume a b :=
    (((continuousOn_kernel s z).mono (fun _ hx => pos _ hx)).mul
      (show Continuous (fun x : ℝ => 1+z*x) by fun_prop).continuousOn).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => boundary_deriv hs z (pos x hx)) ((ib.const_mul _).sub ((im _).const_mul _))
  rw [intervalIntegral.integral_sub (ib.const_mul _) ((im _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  have g : ∀ x ∈ uIcc a b, polynomialKernel s p z x = basic s z x + A*z^2*kernel (s+2) z x +
      B*z^3*kernel (s+2+1) z x := by
    intro x hx
    have h := pos x hx
    rw [polynomialKernel,hp,basic,kernel_add_one _ _ _ h,show s+2=s+1+1 by ring,
      kernel_add_one _ _ _ h,kernel_add_one _ _ _ h]
    ring
  simp only [cubicCutoff, cutoff, correction, Finset.sum_range_one, Nat.cast_zero, add_zero,
    one_mul, primitive, hs, ↓reduceIte]
  rw [intervalIntegral.integral_congr g, intervalIntegral.integral_add
    (ib.add ((im _).const_mul _)) ((im _).const_mul _),
    intervalIntegral.integral_add ib ((im _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  linear_combination (norm := skip) e / s
  field_simp [hs]
  ring

/-- Evaluation of the cubic finite part with independent lower and upper cutoffs. -/
lemma tendsto_cubic {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}
    {s : ℂ} (hs : s ≠ 0) (h : 0 < (s + 2).re) (p : ℂ → ℂ) (A B : ℂ)
      (hp : ∀ t, p t = 1+t+A*t^2+B*t^3)
    {z : ℂ} (hz : 0 < z.re) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => cubicCutoff s p z (a n) (b n)) l
      (𝓝 (z^(-s) * Gamma (s+2) * (1/s + A + B*(s+2)))) := by
  have hn := ne_of_apply_ne Complex.re (by simpa using hz.ne' : z.re ≠ (0:ℂ).re)
  have momentLimit {y : ℂ} (hy : 0 < y.re) :
      Tendsto (fun n => ∫ x in a n..b n, kernel y z x) l (𝓝 (z^(-y) * Gamma y)) := by
    rw [← laplace hy hz]
    exact tendsto_integral (integrableOn_kernel hy hz) ha hb
  have m := momentLimit h
  have n := momentLimit (y := s+2+1) (by rw [add_re, one_re]; linarith)
  have g := ((((big s hz).comp hb).sub ((small h z).comp ha)).add
    (m.const_mul (z^2))).div_const s
  have t := (g.add (m.const_mul (A*z^2))).add (n.const_mul (B*z^3))
  have u : z^(-(s+2)) = z^(-s)/z^2 := by rw [neg_add,← sub_eq_add_neg,cpow_sub _ _ hn,cpow_ofNat]
  have v : z^(-(s+2+1)) = z^(-s)/z^3 := by
    rw [show -(s+2+1) = -s-3 by ring,cpow_sub _ _ hn,cpow_ofNat]
  rw [u,v,Gamma_add_one _ (ne_of_apply_ne Complex.re (by simpa using h.ne'))] at t
  convert t.congr' (f₂ := fun n => cubicCutoff s p z (a n) (b n)) ?_ using 2
  · field_simp
    ring
  · filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
      with j hj aj bj using (split_cubic hs p A B z hp hj ((le_of_lt aj).trans bj)).symm
end FinitePart
