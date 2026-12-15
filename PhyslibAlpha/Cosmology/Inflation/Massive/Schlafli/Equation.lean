/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Kernel

/-!
# Modified Bessel equation in the right half-plane

## i. Overview

Exponential decay controls all derivatives on each smaller half-plane.
Integration by parts gives equal and opposite boundary terms at the split.

## ii. Key results

- `mode_deriv` differentiates the damped moments.
- `equation` gives the first-order system for the kernel.

## iii. Table of contents

- A. Differentiating the integral
- B. Integration by parts

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. Differentiating the integral
-/

/-- Phase multiplying the complex damping parameter. -/
def freq (t : ℝ) : ℂ := (t:ℂ) + 1/t

/-- Integrand after n derivatives with respect to z. -/
def modeTerm (y : ℝ) (n : ℕ) (z : ℂ) (t : ℝ) :=
  (-freq t)^n * ((t:ℂ)^(ix y-1)*exp (-z*freq t))

/-- Upper integral of the differentiated kernel. -/
def modeInt (y : ℝ) (n : ℕ) (z : ℂ) := ∫ t in Ioi (1:ℝ), modeTerm y n z t

/-- Real majorant on a region with damping at least a. -/
def envelope (n : ℕ) (a t : ℝ) := (2*t)^n * Real.exp (-a*t)

variable (y : ℝ) (n : ℕ) {z : ℂ} {t : ℝ}

lemma mode_zero (z : ℂ) : modeInt y 0 z = half y z := by
  rw [modeInt,half]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold modeTerm freq DampedMoment.kernel
  rw [mul_add,exp_add]
  simp only [pow_zero,one_mul,mul_one_div,neg_mul,mul_assoc]

private lemma env_int (a : ℝ) (ha : 0 < a) : IntegrableOn (envelope n a) (Ioi 1) := by
  have e : IntegrableOn (fun t : ℝ => t^(n:ℝ)*Real.exp (-a*t)) (Ioi (0:ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (n:ℝ)) (p := 1) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) one_pos ha
  apply ((e.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (2^n:ℝ)).congr
  filter_upwards with t
  simp [envelope,mul_pow,mul_assoc]

lemma mode_cont (z : ℂ) : ContinuousOn (modeTerm y n z) (Ioi 0) := by
  intro t ht
  have h := mem_Ioi.mp ht
  have hn := ofReal_ne_zero.mpr h.ne'
  have e : ContinuousAt freq t := by unfold freq; fun_prop
  apply ContinuousAt.continuousWithinAt
  exact (e.neg.pow _).mul ((continuous_ofReal.continuousAt.cpow continuousAt_const
    (mem_slitPlane_iff.mpr (.inl h))).mul ((continuousAt_const.mul e).cexp))

lemma decay_bound {a : ℝ} (ha : 0 < a) (hz : a ≤ z.re) (ht : 1 < t) :
    ‖exp (-z*freq t)‖ ≤ Real.exp (-a*t) := by
  have h := zero_lt_one.trans ht
  rw [norm_exp,Real.exp_le_exp,freq,← ofReal_one,← ofReal_div,← ofReal_add]
  simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul hz (le_add_of_nonneg_right (by positivity)) h.le (ha.le.trans hz)

lemma mode_bound {a : ℝ} (ha : 0 < a) (hz : a ≤ z.re) (ht : 1 < t) :
    ‖modeTerm y n z t‖ ≤ envelope n a t := by
  have h := zero_lt_one.trans ht
  have u : 1/t ≤ 1 := (div_le_self zero_le_one ht.le)
  have f : ‖freq t‖ ≤ 2*t := by
    rw [freq,← ofReal_one,← ofReal_div,← ofReal_add,norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  rw [modeTerm,norm_mul,norm_pow,norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos h,
    show (ix y-1).re = -1 by simp [ix],Real.rpow_neg_one]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) f _)
    ((mul_le_of_le_one_left (norm_nonneg _) (by simpa using u)).trans (decay_bound ha hz ht))
    (by positivity) (by positivity)

lemma mode_int (hz : 0 < z.re) : IntegrableOn (modeTerm y n z) (Ioi 1) := by
  apply (env_int n _ hz).mono'
    (((mode_cont y n z).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using mode_bound y n hz le_rfl ht

lemma mode_deriv (hz : 0 < z.re) :
    HasDerivAt (modeInt y n) (modeInt y (n+1) z) z := by
  have hd : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hz))
  have hm (j : ℕ) (w : ℂ) := ((mode_cont y j w).mono
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi (μ := volume)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hd (.of_forall (hm n))
    (mode_int y n hz) (hm (n+1) z) ?_ (env_int (n+1) _ (half_pos hz)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun w hw => mode_bound y _ (half_pos hz) (le_of_lt hw) ht
  · filter_upwards with t
    intro w _
    apply (((((hasDerivAt_id' w).neg.mul_const (freq t)).cexp).const_mul
      ((t:ℂ)^(ix y-1))).const_mul ((-freq t)^n)).congr_deriv
    simp only [modeTerm,Pi.neg_apply,pow_succ]
    ring

/-!
## B. Integration by parts
-/

/-- Boundary expression for the integrated Bessel equation. -/
def primitive (y : ℝ) (z : ℂ) (t : ℝ) :=
  (ix y+z*((t:ℂ)-1/t))*(t:ℂ)^(ix y)*exp (-z*freq t)

lemma primitive_deriv (hy : y ≠ 0) (z : ℂ) (ht : 0 < t) :
    HasDerivAt (primitive y z)
      ((ix y^2+4*z^2)*modeTerm y 0 z t-z*modeTerm y 1 z t-z^2*modeTerm y 2 z t) t := by
  have hn := ofReal_ne_zero.mpr ht.ne'
  have d := (hasDerivAt_const t (1:ℂ)).div (dreal t) hn
  apply ((((((dreal t).sub d).const_mul z).const_add (ix y)).mul
    (hasDerivAt_ofReal_cpow_const ht.ne' (ix_ne y hy))).mul
      ((((dreal t).add d).const_mul (-z)).cexp)).congr_deriv
  simp only [modeTerm,freq,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,
    cpow_sub _ _ hn,cpow_one]
  field_simp
  ring

lemma primitive_zero (hz : 0 < z.re) : Tendsto (primitive y z) atTop (𝓝 0) := by
  have b := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hz).const_mul
    (‖ix y‖+2*‖z‖)
  rw [mul_zero] at b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ b
  filter_upwards [eventually_gt_atTop 1] with t ht
  have h := zero_lt_one.trans ht
  have u : 1/t ≤ 1 := div_le_self zero_le_one ht.le
  simp only [primitive,norm_mul,norm_cpow_eq_rpow_re_of_pos h,
    show (ix y).re = 0 by simp [ix], Real.rpow_zero,mul_one, Real.rpow_one]
  rw [← mul_assoc]
  apply mul_le_mul _ (decay_bound hz le_rfl ht) (norm_nonneg _) (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have e := norm_sub_le (t:ℂ) (1/t)
  rw [norm_div,norm_one,norm_real,Real.norm_eq_abs,abs_of_pos h] at e
  nlinarith [norm_nonneg (ix y),norm_nonneg z]

private lemma half_eom (hy : y ≠ 0) (hz : 0 < z.re) :
    z^2*modeInt y 2 z + z*modeInt y 1 z - (ix y^2+4*z^2)*half y z =
      ix y * exp (-z*2) := by
  have a := (mode_int y 0 hz).const_mul (ix y^2+4*z^2)
  have b := (mode_int y 1 hz).const_mul z
  have c := (mode_int y 2 hz).const_mul (z^2)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto
    (primitive_deriv y hy z one_pos).continuousAt.continuousWithinAt
    (fun x hx => primitive_deriv y hy z (zero_lt_one.trans hx))
    ((a.sub b).sub c) (primitive_zero y hz)
  have ab : Integrable (fun t => (ix y^2+4*z^2)*modeTerm y 0 z t-z*modeTerm y 1 z t)
      (volume.restrict (Ioi 1)) := a.sub b
  rw [integral_sub ab c,integral_sub a b,integral_const_mul,integral_const_mul,
      integral_const_mul] at e
  simp only [primitive,freq,ofReal_one,one_div,inv_one,sub_self,mul_zero,add_zero,one_cpow,
    mul_one,show (1:ℂ)+1=2 by norm_num] at e
  rw [← mode_zero]
  unfold modeInt
  linear_combination -e

/-- Average of the first derivatives for the two imaginary orders. -/
def velocity (m : ℝ) (z : ℂ) := (modeInt m 1 z + modeInt (-m) 1 z)/2

/-- K_{iμ}(2z) solves the modified Bessel equation directly in the
open right half-plane of the Abel prescription. -/
lemma equation (hy : y ≠ 0) (hz : 0 < z.re) :
    HasDerivAt (kernel y) (velocity y z) z ∧
    HasDerivAt (velocity y)
      (((4*z^2-(y:ℂ)^2)*kernel y z-z*velocity y z)/z^2) z := by
  constructor
  · have h := ((mode_deriv y 0 hz).add (mode_deriv (-y) 0 hz)).div_const 2
    have e (m : ℝ) : modeInt m 0 = half m := funext (mode_zero m)
    rw [e,e] at h
    exact h
  · apply (((mode_deriv y 1 hz).add (mode_deriv (-y) 1 hz)).div_const 2).congr_deriv
    have phase_sq : ix y ^ 2 = -(y:ℂ)^2 := by simp [ix, mul_pow, I_sq]
    have e := half_eom y hy hz
    have f := half_eom (-y) (neg_ne_zero.mpr hy) hz
    rw [show ix (-y) = -ix y by simp [ix],neg_sq,phase_sq] at f
    rw [phase_sq] at e
    have hn := ne_of_apply_ne Complex.re (show z.re ≠ (0:ℂ).re from hz.ne')
    unfold kernel velocity
    field_simp
    linear_combination e + f

end Cosmology.Inflation.Massive.Schlafli
