/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.DampedMoment

/-!
# Schläfli integral for imaginary order

## i. Overview

Split the integral at one and invert the variable on the lower interval.
One integration by parts raises the real part of the Mellin parameter
to one. The two endpoint terms cancel in the sum.

## ii. Key results

- `half_eval` separates the Gamma term and the remainder.
- `outgoing_abel` takes the Abel limit at a fixed positive argument.
- `branch` determines the phase from the principal logarithm.

## iii. Table of contents

- A. Mellin moments and boundary terms
- B. Continuation to the negative imaginary axis

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. Mellin moments and boundary terms
-/

/-- The imaginary order of the modified Bessel kernel. -/
def ix (x : ℝ) : ℂ := x * I

/-- Normalizing square root of π. -/
def S : ℂ := ↑(Real.sqrt Real.pi)

/-- Coefficient of the branch with exponent `iy`, in the phase convention
where the outgoing wave is asymptotic to `exp(ix) / √(2x)`. -/
def late (y : ℝ) := Complex.exp ((Real.pi:ℂ)*y/2-I*Real.pi/4) *
  Gamma (-ix y)*(2:ℂ)^(-ix y)/(2*S)

lemma dreal (x : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
  simpa using (hasDerivAt_id' x).ofReal_comp

/-- Upper half of the integral after splitting at one. -/
def half (y : ℝ) (z : ℂ) :=
  ∫ t in Ioi (1:ℝ), DampedMoment.kernel (ix y) z t * exp (-z/t)

/-- Modified Bessel kernel of order `im` and argument `2z` for `0 < z.re`. -/
def kernel (m : ℝ) (z : ℂ) := (half m z + half (-m) z)/2

/-- Lower moment on the unit interval after one integration by parts. -/
def lower (y : ℝ) (z : ℂ) := ∫ t in Ioc (0:ℝ) 1, DampedMoment.kernel (ix y+1) z t

/-- Upper integrand with its leading Mellin term subtracted. -/
def remTerm (y : ℝ) (z : ℂ) (t : ℝ) := DampedMoment.kernel (ix y) z t * (exp (-z/t)-1)

/-- Integrated upper correction beyond the unit scale. -/
def rem (y : ℝ) (z : ℂ) := ∫ t in Ioi (1:ℝ), remTerm y z t

/-- Combined upper and lower corrections for one imaginary order. -/
def remainder (y : ℝ) (z : ℂ) := rem y z - z * lower y z / ix y

variable (y : ℝ) {z : ℂ}

lemma ix_ne (hy : y ≠ 0) : ix y ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero

private lemma lower_norm (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖DampedMoment.kernel (ix y+1) z t‖ ≤ 1 := by
  simp only [DampedMoment.kernel,add_sub_cancel_right,norm_mul,
    norm_cpow_eq_rpow_re_of_pos ht,norm_exp]
  simp [ix]
  exact mul_nonneg hz ht.le

private lemma upper_norm (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖DampedMoment.kernel (ix y) z t‖ ≤ 1/t := by
  have h := lower_norm y hz ht
  rw [DampedMoment.kernel_add_one _ _ _ ht,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  exact (le_div_iff₀ ht).mpr h

private lemma rem_norm (hz : 0 ≤ z.re) {t : ℝ} (ht : 1 < t) :
    ‖remTerm y z t‖ ≤ 2*‖z‖*t^(-2:ℝ) := by
  have ht' := zero_lt_one.trans ht
  have e : ‖exp (-z/t)-1‖ ≤ 2*‖-z/t‖ := by
    rcases le_or_gt ‖-z/t‖ 1 with h|h
    · exact norm_exp_sub_one_le h
    have k : ‖exp (-z/t)‖ ≤ 1 := by
      rw [norm_exp,Real.exp_le_one_iff,div_ofReal_re,neg_re]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht'.le
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  unfold remTerm
  rw [norm_mul]
  apply (mul_le_mul (upper_norm y hz ht') e (norm_nonneg _) (by positivity)).trans
  rw [norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos ht',
    Real.rpow_neg ht'.le,Real.rpow_two]
  exact le_of_eq (by ring)

private lemma rem_meas (z : ℂ) :
    AEStronglyMeasurable (remTerm y z) (volume.restrict (Ioi 1)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  apply ((DampedMoment.continuousOn_kernel _ _).mono (Ioi_subset_Ioi zero_le_one)).mul
  exact ((continuousOn_const.div continuous_ofReal.continuousOn
    (fun _ hx => ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne')).cexp).sub continuousOn_const

private lemma cont_rem (z : ℂ) :
    ContinuousWithinAt (rem y) {w : ℂ | 0 ≤ w.re} z := by
  apply continuousWithinAt_of_dominated (bound := fun t => 2*(‖z‖+1)*t^(-2:ℝ))
    (.of_forall (rem_meas y)) _
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hn := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    apply ContinuousAt.continuousWithinAt
    unfold remTerm DampedMoment.kernel
    fun_prop
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds
        (show ‖z‖ < ‖z‖+1 by linarith)))] with w hw he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have p := zero_lt_one.trans (mem_Ioi.mp ht)
    exact (rem_norm y hw ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_lt he) (by norm_num)) (by positivity))

lemma cont_remainder (z : ℂ) :
    ContinuousWithinAt (remainder y) {w : ℂ | 0 ≤ w.re} z := by
  have h : ContinuousWithinAt (lower y) {w : ℂ | 0 ≤ w.re} z := by
    apply continuousWithinAt_of_dominated (bound := fun _ => 1)
      (.of_forall fun _ =>
        ((DampedMoment.continuousOn_kernel _ _).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) _ (integrableOn_const (by simp))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      unfold DampedMoment.kernel
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact lower_norm y hw ht.1
  exact (cont_rem y z).sub ((continuousWithinAt_id.mul h).div_const _)

lemma remainder_zero : remainder y 0 = 0 := by simp [remainder,rem,remTerm]

lemma upper_integrable (hz : 0 < z.re) :
    IntegrableOn (DampedMoment.kernel (ix y) z) (Ioi 1) := by
  have p := DampedMoment.integrableOn_kernel (a := ix y+1) (by simp [ix]) hz
  apply ((p.mono_set (Ioi_subset_Ioi zero_le_one)).norm).mono'
    (((DampedMoment.continuousOn_kernel _ _).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := zero_lt_one.trans (mem_Ioi.mp ht)
  rw [DampedMoment.kernel_add_one _ _ _ h,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact le_mul_of_one_le_right (norm_nonneg _) (le_of_lt ht)

private lemma primitive (hy : y ≠ 0) (hz : 0 < z.re) :
    ix y * (∫ t in Ioi (1:ℝ), DampedMoment.kernel (ix y) z t) -
      z * (∫ t in Ioi (1:ℝ), DampedMoment.kernel (ix y+1) z t) = -exp (-z) := by
  have ht := (DampedMoment.integrableOn_kernel (a := ix y+1) (by simp [ix]) hz).mono_set
    (Ioi_subset_Ioi zero_le_one)
  let P := DampedMoment.kernel (ix y+1) z
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt P
      (ix y * DampedMoment.kernel (ix y) z x - z * DampedMoment.kernel (ix y+1) z x) x := by
    unfold P DampedMoment.kernel
    simp only [add_sub_cancel_right]
    apply ((hasDerivAt_ofReal_cpow_const hx.ne' (ix_ne y hy)).mul
      ((dreal x).const_mul z).neg.cexp).congr_deriv
    simp only [Pi.neg_apply]
    ring
  have lim : Tendsto P atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hz))).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [P,DampedMoment.kernel,norm_cpow_eq_rpow_re_of_pos hx,ix,norm_exp]
  have a := integral_Ioi_of_hasDerivAt_of_tendsto
    (d 1 one_pos).continuousAt.continuousWithinAt
    (fun x hx => d x (zero_lt_one.trans hx))
    (((upper_integrable y hz).const_mul (ix y)).sub (ht.const_mul z)) lim
  rw [integral_sub ((upper_integrable y hz).const_mul _) (ht.const_mul _),
    integral_const_mul,integral_const_mul] at a
  simpa [P,DampedMoment.kernel] using a

/-- Each half-integral contains a boundary contribution at the split point. -/
lemma half_eval (hy : y ≠ 0) (hz : 0 < z.re) :
    half y z = z^(-ix y)*Gamma (ix y) - exp (-z)/ix y + remainder y z := by
  have d := primitive y hy hz
  have hn := ix_ne y hy
  have zn := ne_of_apply_ne Complex.re (show z.re ≠ (0:ℂ).re from hz.ne')
  have g := DampedMoment.laplace (a := ix y + 1) (by simp [ix]) hz
  have h := DampedMoment.integrableOn_kernel (a := ix y+1) (by simp [ix]) hz
  have sp := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self))
      (h.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at sp
  unfold DampedMoment.ray at g
  rw [sp, Gamma_add_one _ hn,show -(ix y+1)= -ix y-1 by ring,cpow_sub _ _ zn,cpow_one] at g
  have ir : IntegrableOn (remTerm y z) (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos).const_mul
      (2*‖z‖)).mono' (rem_meas y z)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using rem_norm y hz.le ht
  have split : half y z = (∫ t in Ioi (1:ℝ), DampedMoment.kernel (ix y) z t) + rem y z := by
    rw [half,rem,← integral_add (upper_integrable y hz) ir]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold remTerm
    ring
  rw [split,remainder,lower]
  field_simp
  field_simp at g
  linear_combination d + g

/-- After integrating by parts the remainder is continuous up to the
imaginary axis, including zero. -/
def continuation (m : ℝ) (z : ℂ) :=
  (z^(-ix m)*Gamma (ix m) + z^(-ix (-m))*Gamma (ix (-m)) +
    (remainder m z + remainder (-m) z))/2

lemma kernel_eq (hy : y ≠ 0) (hz : 0 < z.re) : kernel y z = continuation y z := by
  rw [kernel,half_eval y hy hz,half_eval (-y) (neg_ne_zero.mpr hy) hz,continuation,
    show ix (-y) = -ix y by simp [ix]]
  rw [div_neg]
  ring

/-!
## B. Continuation to the negative imaginary axis
-/

/-- Abel boundary value of the argument z at positive frequency x. -/
def edge (x : ℝ) := -I*((x:ℂ)/2)

/-- Constant phase and normalization of the outgoing solution. -/
def factor := exp (-I*Real.pi/4)/S

/-- Normalized mode on the imaginary boundary. -/
def outgoing (m x : ℝ) := factor * continuation m (edge x)

/-- The Abel boundary of the two genuine integrals, at fixed positive argument. -/
lemma outgoing_abel (hy : y ≠ 0) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun e : ℝ => factor * kernel y (e + edge x)) (𝓝[>] 0)
      (𝓝 (outgoing y x)) := by
  have hx' : edge x ∈ slitPlane := mem_slitPlane_iff.mpr
    (.inr (by simp [edge,hx.ne']))
  have hc (m : ℝ) : ContinuousAt (fun z : ℂ => z^(-ix m)*Gamma (ix m)) (edge x) :=
    (continuousAt_id.cpow continuousAt_const hx').mul continuousAt_const
  have cont : ContinuousWithinAt (continuation y) {w : ℂ | 0 ≤ w.re} (edge x) :=
    (((hc y).continuousWithinAt.add (hc (-y)).continuousWithinAt).add
      ((cont_remainder y _).add (cont_remainder (-y) _))).div_const _
  have p (e : ℝ) (he : 0 < e) : 0 < ((e:ℂ)+edge x).re := by simpa [edge] using he
  have h : Tendsto (fun e : ℝ => (e:ℂ)+edge x) (𝓝[>] 0)
      (𝓝[{w : ℂ | 0 ≤ w.re}] (edge x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).add_const (edge x)
    · filter_upwards [self_mem_nhdsWithin] with e he using (p e he).le
  apply ((cont.tendsto.comp h).const_mul factor).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  simp [kernel_eq y hy (p e he)]

lemma branch (x : ℝ) (hx : 0 < x) :
    factor*(edge x^(-ix (-y))*Gamma (ix (-y)))/2 = late y*(x:ℂ)^ix y := by
  have arg : (-I).arg + ((x:ℂ)/2).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_I,show (x:ℂ)/2=↑(x/2:ℝ) by push_cast; rfl,arg_ofReal_of_nonneg (by positivity)]
    constructor <;> linarith [Real.pi_pos]
  rw [show ix (-y) = -ix y by simp [ix], neg_neg, edge, mul_cpow arg,
    show (x:ℂ)/2=(x:ℂ)/(↑(2:ℝ):ℂ) by norm_num,div_cpow_ofReal_nonneg hx.le zero_le_two,
    ofReal_ofNat,late,cpow_neg,factor,cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),log_neg_I,
    show -(↑Real.pi/2)*I*ix y=(Real.pi:ℂ)*y/2 by unfold ix;ring_nf;rw [I_sq];ring_nf,
    sub_eq_add_neg,exp_add]
  ring_nf

end Cosmology.Inflation.Massive.Schlafli
