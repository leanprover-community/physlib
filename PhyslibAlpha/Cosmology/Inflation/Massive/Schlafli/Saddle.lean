/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Boundary
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Regularizing the amplitude at the saddle

## i. Overview

The substitution `t = s²` gives the phase `2 + (s − 1/s)²`. Subtracting
the Gaussian amplitude creates a zero at the stationary point. A divided
difference removes the singularity in the quotient by the phase derivative.

## ii. Key results

- `V_int` proves integrability of the derivative of the quotient.
- `residual` bounds the difference integral uniformly in the tilt.

## iii. Table of contents

- A. Amplitude estimates
- B. Bound on the oscillatory integral

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli.Saddle

/-!
## A. Amplitude estimates
-/

/-- Exponent after substituting the square of the integration variable. -/
def a (m : ℝ) := 2*ix m-1

/-- Amplitude after subtracting the Gaussian contribution. -/
def A (m : ℝ) (w : ℂ) := w^a m + w^a (-m) - (1+1/w^2)

/-- First derivative of the phase after the square substitution. -/
def D (s : ℝ) := 2*(s-1/s^3)

/-- Second derivative of the phase after the square substitution. -/
def D₂ (s : ℝ) := 2+6/s^4

/-- Amplitude divided by the phase derivative with the saddle removed by a slope. -/
def Q (m : ℝ) (w : ℂ) := dslope (A m) 1 w * w^3 / (2*(w+1)*(w^2+1))

/-- Derivative of the regularized amplitude quotient on the positive ray. -/
def V (m s : ℝ) := deriv (Q m) (s:ℂ)

/-- Derivative of the subtracted amplitude on the positive ray. -/
def B (m : ℝ) (s : ℝ) := a m*(s:ℂ)^(a m-1) + a (-m)*(s:ℂ)^(a (-m)-1) + 2/s^3

variable (m : ℝ) {s : ℝ}

lemma analytic (h : 0 < s) : AnalyticAt ℂ (Q m) s := by
  have d : DifferentiableOn ℂ (A m) slitPlane := by
    intro w hw
    have e := (hasDerivAt_id' w).differentiableAt
    exact ((e.cpow_const hw |>.add (e.cpow_const hw)).sub
      ((differentiableAt_const (1:ℂ)).add ((differentiableAt_const (1:ℂ)).div
        (e.pow 2) (pow_ne_zero _ (slitPlane_ne_zero hw))))).differentiableWithinAt
  have b := d.analyticAt (isOpen_slitPlane.mem_nhds
    (mem_slitPlane_iff.mpr (Or.inl h) : (s:ℂ) ∈ slitPlane))
  have ne : 2*((s:ℂ)+1)*(s^2+1) ≠ 0 := by
    exact_mod_cast (by positivity : (2:ℝ)*(s+1)*(s^2+1) ≠ 0)
  exact ((b.dslope 1).mul (analyticAt_id.pow 3)).div (by fun_prop) ne

lemma contV : ContinuousOn (V m) (Ioi 0) := by
  intro s hs
  exact ((analytic m hs).deriv.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt

lemma A_bound (h : 1 < s) : ‖A m s‖ ≤ 4 := by
  have p := zero_lt_one.trans h
  have b (y : ℝ) : ‖(s:ℂ)^a y‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos p,show (a y).re = -1 by simp [a,ix],Real.rpow_neg_one]
    simpa only [one_div] using (div_le_self zero_le_one h.le)
  apply (norm_sub_le _ _).trans
  have c : ‖(1:ℂ)/s^2‖ ≤ 1 := by
    rw [norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos p,norm_one]
    exact div_le_self zero_le_one (one_le_pow₀ h.le)
  have d := (norm_add_le (1:ℂ) (1/s^2)).trans (add_le_add (le_of_eq norm_one) c)
  linarith [(norm_add_le _ _).trans (add_le_add (b m) (b (-m)))]

lemma B_bound (h : 1 < s) : ‖B m s‖ ≤ (‖a m‖+‖a (-m)‖+2)/s := by
  have p := zero_lt_one.trans h
  have b (y : ℝ) : ‖a y*(s:ℂ)^(a y-1)‖ ≤ ‖a y‖/s := by
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos p,show (a y-1).re = -2 by simp [a,ix]; norm_num,
      Real.rpow_neg p.le,Real.rpow_two,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) p (by nlinarith)
  apply (norm_add_le _ _).trans
  rw [add_div,add_div]
  apply add_le_add ((norm_add_le _ _).trans (add_le_add (b m) (b (-m))))
  rw [norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos p,norm_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) p (by nlinarith [one_le_pow₀ (n:=2) h.le])

lemma D_lo (h : 1 < s) : 0 < D s := by
  unfold D
  have b := div_le_self (a := (1:ℝ)) zero_le_one (one_le_pow₀ (n:=3) h.le)
  linarith

lemma D_tail (h : 2 < s) : s ≤ D s := by
  unfold D
  have b := div_le_self (a := (1:ℝ)) zero_le_one (one_le_pow₀ (a:=s) (n:=3) (by linarith))
  linarith

lemma ratio (h : 1 < s) : Q m s = A m s / (D s:ℂ) := by
  have p := zero_lt_one.trans h
  have ne := ofReal_ne_zero.mpr p.ne'
  have ns : (s:ℂ) ≠ 1 := by exact_mod_cast h.ne'
  have dp : (D s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (D_lo h).ne'
  have e : (D s:ℂ) = 2*((s:ℂ)-1)*(s+1)*(s^2+1)/s^3 := by
    unfold D
    push_cast
    field_simp
    ring
  rw [Q,dslope_of_ne _ ns,slope_def_field,show A m 1=0 by simp [A],sub_zero,eq_div_iff dp,e]
  have b : (s:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : s+1 ≠ 0)
  have c : (s:ℂ)^2+1 ≠ 0 := by exact_mod_cast (by positivity : s^2+1 ≠ 0)
  field_simp [sub_ne_zero.mpr ns]

lemma ratio_deriv (h : 1 < s) :
    V m s = B m s / D s - A m s * D₂ s / (D s:ℂ)^2 := by
  have p := zero_lt_one.trans h
  have ne := ofReal_ne_zero.mpr p.ne'
  have q : (s:ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (.inl p)
  have d (y : ℝ) := ((hasDerivAt_id' (s:ℂ)).cpow_const (c := a y) q).comp_ofReal
  have da : HasDerivAt (fun t : ℝ => A m t) (B m s) s := by
    apply (((d m).add (d (-m))).sub (((hasDerivAt_const s (1:ℂ)).div
      ((dreal s).pow 2) (pow_ne_zero _ ne)).const_add 1)).congr_deriv
    simp only [B,Pi.pow_apply]
    field_simp
    ring
  have dd : HasDerivAt (fun t : ℝ => (D t:ℂ)) (D₂ s:ℂ) s := by
    unfold D D₂
    push_cast
    apply (((dreal s).sub ((hasDerivAt_const s (1:ℂ)).div
      ((dreal s).pow 3) (pow_ne_zero _ ne))).const_mul 2).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  have dv : HasDerivAt (fun t : ℝ => Q m t) (V m s) s :=
    (analytic m p).differentiableAt.hasDerivAt.comp_ofReal
  have r := ofReal_ne_zero.mpr (D_lo h).ne'
  apply dv.unique
  apply HasDerivAt.congr_of_eventuallyEq _ ((eventually_gt_nhds h).mono fun _ ht => ratio m ht)
  apply (da.div dd r).congr_deriv
  field_simp

lemma V_bound (h : 2 < s) : ‖V m s‖ ≤ (‖a m‖+‖a (-m)‖+2+4*8)/s^2 := by
  have b : 1 < s := by linarith
  have p := zero_lt_one.trans b
  have d := D_tail h
  have g : ‖(D₂ s:ℂ)‖ ≤ 8 := by
    rw [norm_real,Real.norm_eq_abs,D₂,abs_of_pos (by positivity)]
    linarith [div_le_self (by norm_num : (0:ℝ) ≤ 6) (one_le_pow₀ (n:=4) b.le)]
  rw [ratio_deriv m b]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_div,norm_pow,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (D_lo b),
    add_div, sq s,← div_div (‖a m‖+‖a (-m)‖+2) s s]
  exact add_le_add (div_le_div₀ (by positivity) (B_bound m b) p d)
    (div_le_div₀ (by norm_num) (mul_le_mul (A_bound m b) g (norm_nonneg _) (by norm_num))
      (by positivity) (by rw [← sq];exact pow_le_pow_left₀ p.le d 2))

lemma V_int : IntegrableOn (V m) (Ioi 1) := by
  have t : IntegrableOn (V m) (Ioi 2) := by
    apply ((integrableOn_Ioi_rpow_of_lt (a:=-2) (by norm_num)
      (by norm_num : (0:ℝ)<2)).const_mul (‖a m‖+‖a (-m)‖+2+4*8)).mono'
    · exact ((contV m).mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.rpow_neg (by linarith [mem_Ioi.mp hs] : 0 ≤ s),Real.rpow_two,← div_eq_mul_inv]
      exact V_bound m hs
  have i : IntegrableOn (V m) (Icc 1 2) :=
    ((contV m).mono (show Icc 1 2 ⊆ Ioi (0:ℝ)
      from fun _ hx => zero_lt_one.trans_le hx.1)).integrableOn_Icc
  exact (integrableOn_union.mpr ⟨i,t⟩).mono_set fun x hx =>
    (le_or_gt x 2).imp_left fun h => ⟨(mem_Ioi.mp hx).le,h⟩

/-!
## B. Bound on the oscillatory integral
-/

/-- Exponential weight after the square substitution. -/
def E (z : ℂ) (s : ℝ) := exp (-z*freq (s^2))

variable {z : ℂ}
lemma E_bound (hz : 0 < z.re) (h : 1 ≤ s) : ‖E z s‖ ≤ 1 := by
  rw [E,norm_exp,Real.exp_le_one_iff,freq,← ofReal_one,← ofReal_div,← ofReal_add,
    mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re]
  have hp := zero_lt_one.trans_le h
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (by positivity)

lemma E_deriv (z : ℂ) (h : 0 < s) : HasDerivAt (E z) (-z * D s * E z s) s := by
  have hn := ofReal_ne_zero.mpr h.ne'
  have d := (dreal s).pow 2
  unfold E freq D
  push_cast
  have h := d.add ((hasDerivAt_const s (1:ℂ)).div d (pow_ne_zero _ hn))
  apply ((h.const_mul (-z)).cexp).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply]
  field_simp
  ring

lemma QE_zero (hz : 0 < z.re) :
    Tendsto (fun s : ℝ => Q m s*E z s) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop (tendsto_id (x := atTop (α:=ℝ))))
  filter_upwards [eventually_gt_atTop 2] with s h
  have b : 1 < s := by linarith
  rw [norm_mul,ratio m b,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (D_lo b)]
  exact (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (D_lo b).le) (E_bound hz b.le)).trans
    (div_le_div₀ (by norm_num) (A_bound m b) (zero_lt_one.trans b) (D_tail h))

lemma VE_int (hz : 0 < z.re) : IntegrableOn (fun s : ℝ => V m s*E z s) (Ioi 1) := by
  apply (V_int m).norm.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((contV m).mono (Ioi_subset_Ioi zero_le_one)).mul
      fun _ hs => (E_deriv z (zero_lt_one.trans hs)).continuousAt.continuousWithinAt
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (E_bound hz (mem_Ioi.mp hs).le)

/-- Endpoint and integrated derivative contributions to the remainder bound. -/
def majorant (m : ℝ) := (∫ s in Ioi (1:ℝ), ‖V m s‖) + ‖Q m 1‖

lemma residual (hz : 0 < z.re) (h : IntegrableOn (fun s : ℝ => A m s*E z s) (Ioi 1)) :
    ‖z*(∫ s in Ioi (1:ℝ), A m s*E z s)‖ ≤ majorant m := by
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t : ℝ => Q m t) (V m s) s :=
    (analytic m hs).differentiableAt.hasDerivAt.comp_ofReal
  have j := integral_Ioi_of_hasDerivAt_of_tendsto
    ((d 1 one_pos).mul (E_deriv z one_pos)).continuousAt.continuousWithinAt
    (f' := fun s => V m s*E z s-z*(A m s*E z s))
    (fun s hs => by
      have q := ofReal_ne_zero.mpr (D_lo hs).ne'
      have p := zero_lt_one.trans (mem_Ioi.mp hs)
      apply ((d s p).mul (E_deriv z p)).congr_deriv
      rw [ratio m hs]
      field_simp
      ring)
    ((VE_int m hz).sub (h.const_mul z)) (QE_zero m hz)
  rw [integral_sub (VE_int m hz) (h.const_mul z),integral_const_mul,Pi.mul_apply,ofReal_one] at j
  rw [show z*(∫ s in Ioi (1:ℝ), A m s*E z s) =
    (∫ s in Ioi (1:ℝ), V m s*E z s) + Q m 1*E z 1 by linear_combination -j]
  apply (norm_add_le _ _).trans
  apply add_le_add (norm_integral_le_of_norm_le (V_int m).norm _)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (E_bound hz le_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (E_bound hz (mem_Ioi.mp hs).le)
end Cosmology.Inflation.Massive.Schlafli.Saddle
