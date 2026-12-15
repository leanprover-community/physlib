/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Equation
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Boundary values of the kernel and its derivatives

## i. Overview

One integration by parts gives a continuous extension of the first
derivative to the imaginary axis away from the origin. The differential
equation then gives a continuous extension of the second derivative.

## ii. Key results

- `speed_cont` controls the first derivative.
- `edge_equation` gives both derivatives along the boundary ray.

## iii. Table of contents

- A. Continuous extensions
- B. Real derivatives along the ray

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. Continuous extensions
-/

variable (y : ℝ) {z : ℂ}

/-- Moment with one extra inverse power in the derivative identity. -/
def lowerInt (z : ℂ) := ∫ t in Ioi (1:ℝ), modeTerm y 0 z t / t

/-- Continuation of the upper integral to the Abel boundary. -/
def hExt (z : ℂ) := z^(-ix y)*Gamma (ix y) - exp (-z)/ix y + remainder y z

/-- First derivative of the continued half integral obtained by parts. -/
def hVel (z : ℂ) := (-exp (-z*2)-ix y*hExt y z-2*z*lowerInt y z)/z

/-- Symmetric combination of the two continued derivatives. -/
def speed (z : ℂ) := (hVel y z + hVel (-y) z)/2

/-- Closed right half-plane for one-sided boundary limits. -/
def rightSide : Set ℂ := {w : ℂ | 0 ≤ w.re}

private lemma low_bound (hz : z ∈ rightSide) {t : ℝ} (ht : 1 < t) :
    ‖modeTerm y 0 z t / t‖ ≤ t^(-2:ℝ) := by
  have p := zero_lt_one.trans ht
  have h : 0 ≤ z.re := hz
  have e : ‖exp (-z*freq t)‖ ≤ 1 := by
    rw [norm_exp,Real.exp_le_one_iff,freq,← ofReal_one,← ofReal_div,← ofReal_add]
    simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by positivity)
  rw [modeTerm,pow_zero,one_mul,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos p,norm_mul,
    norm_cpow_eq_rpow_re_of_pos p,show (ix y-1).re = -1 by simp [ix], Real.rpow_neg_one,
    Real.rpow_neg p.le,Real.rpow_two]
  apply (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) e) p.le).trans
  exact le_of_eq (by ring)

private lemma low_meas (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => modeTerm y 0 z t / t) (volume.restrict (Ioi 1)) :=
  (((mode_cont y 0 z).mono (Ioi_subset_Ioi zero_le_one)).div continuous_ofReal.continuousOn
    (fun _ ht => ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')).aestronglyMeasurable
      measurableSet_Ioi

lemma low_cont (z : ℂ) : ContinuousWithinAt (lowerInt y) rightSide z := by
  apply continuousWithinAt_of_dominated (bound := fun t : ℝ => t^(-2:ℝ))
    (.of_forall (low_meas y)) _ (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
  · filter_upwards with x
    exact ContinuousAt.continuousWithinAt (by unfold modeTerm;fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using low_bound y hw hx

lemma half_speed (hy : y ≠ 0) (hz : 0 < z.re) :
    modeInt y 1 z = hVel y z := by
  let P := fun t : ℝ => (t:ℂ)^ix y * exp (-z*freq t)
  have hp (t : ℝ) (ht : 0 < t) : HasDerivAt P
      (ix y*modeTerm y 0 z t + z*modeTerm y 1 z t +
        2*z*(modeTerm y 0 z t / t)) t := by
    have hn := ofReal_ne_zero.mpr ht.ne'
    have d := (hasDerivAt_const t (1:ℂ)).div (dreal t) hn
    apply ((hasDerivAt_ofReal_cpow_const ht.ne' (ix_ne y hy)).mul
      (((dreal t).add d).const_mul (-z)).cexp).congr_deriv
    simp only [modeTerm,freq,Pi.add_apply,Pi.div_apply,cpow_sub _ _ hn,cpow_one]
    field_simp
    ring
  have lim : Tendsto P atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      _ (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz)))
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp only [P,norm_mul,norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
      show (ix y).re=0 by simp [ix],Real.rpow_zero,one_mul]
    exact decay_bound hz le_rfl ht
  have a := (mode_int y 0 hz).const_mul (ix y)
  have b := (mode_int y 1 hz).const_mul z
  have ab : IntegrableOn (fun t => ix y*modeTerm y 0 z t + z*modeTerm y 1 z t)
      (Ioi 1) := a.add b
  have c : IntegrableOn (fun t : ℝ => modeTerm y 0 z t/t) (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos).mono' (low_meas y z)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using low_bound y hz.le ht
  have d := c.const_mul (2*z)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto
    (hp 1 one_pos).continuousAt.continuousWithinAt
    (fun x hx => hp x (zero_lt_one.trans hx)) (ab.add d) lim
  rw [integral_add ab d,integral_add a b,integral_const_mul,
    integral_const_mul,integral_const_mul] at e
  simp only [P,freq,ofReal_one,one_div,inv_one,one_cpow,show (1:ℂ)+1=2 by norm_num] at e
  have hn := ne_of_apply_ne Complex.re (show z.re ≠ (0:ℂ).re from hz.ne')
  rw [hVel,hExt,← half_eval y hy hz,← mode_zero,eq_div_iff hn]
  unfold modeInt lowerInt
  linear_combination e

lemma speed_eq (hy : y ≠ 0) (hz : 0 < z.re) : velocity y z = speed y z := by
  rw [velocity,speed,half_speed y hy hz,half_speed (-y) (neg_ne_zero.mpr hy) hz]

lemma speed_cont (hz : z ∈ slitPlane) : ContinuousWithinAt (speed y) rightSide z := by
  have h (m : ℝ) : ContinuousWithinAt (hExt m) rightSide z := by
    apply ContinuousWithinAt.add _ (cont_remainder m z)
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_id.cpow continuousAt_const hz).mul continuousAt_const).sub (by fun_prop)
  have e (m : ℝ) : ContinuousWithinAt (hVel m) rightSide z :=
    (((show ContinuousWithinAt (fun z : ℂ => -exp (-z*2)) rightSide z from
      ContinuousAt.continuousWithinAt (by fun_prop)).sub ((h m).const_mul _)).sub
      ((continuousWithinAt_id.const_mul _).mul (low_cont m z))).div continuousWithinAt_id
      (slitPlane_ne_zero hz)
  exact ((e y).add (e (-y))).div_const _

lemma continuation_cont (hz : z ∈ slitPlane) : ContinuousWithinAt (continuation y) rightSide z := by
  have c (m : ℝ) : ContinuousAt (fun w : ℂ => w^(-ix m)*Gamma (ix m)) z :=
    (continuousAt_id.cpow continuousAt_const hz).mul continuousAt_const
  exact (((c y).continuousWithinAt.add (c (-y)).continuousWithinAt).add
    ((cont_remainder y z).add (cont_remainder (-y) z))).div_const _

/-!
## B. Real derivatives along the ray
-/

lemma edge_slit {x : ℝ} (hx : 0 < x) : edge x ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inr (by simp [edge,hx.ne']))

private lemma to_edge {f g : ℂ → ℂ}
    (cf : ∀ z ∈ slitPlane, ContinuousWithinAt f rightSide z)
    (cg : ∀ z ∈ slitPlane, ContinuousWithinAt g rightSide z)
    (diff : ∀ e : ℝ, 0 < e → ∀ x : ℝ, HasDerivAt (fun t => f (e + edge t))
      (g (e + edge x)) x) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => f (edge t)) (g (edge x)) x := by
  let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x
  have ce : Continuous edge := by unfold edge;fun_prop
  have h : Tendsto (fun p : ℝ × ℝ => (p.1:ℂ)+edge p.2) l (𝓝[rightSide] (edge x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have a : Tendsto (fun p : ℝ × ℝ => p.1) l (𝓝 0) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      simpa [Function.comp_def] using (a.ofReal.add ((ce.tendsto x).comp
        (show Tendsto Prod.snd l (𝓝 x) from tendsto_snd)))
    · filter_upwards [(show Tendsto Prod.fst l (𝓝[>] 0) from
        tendsto_fst).eventually self_mem_nhdsWithin] with p hp
      simpa [rightSide,edge] using (mem_Ioi.mp hp).le
  have k : Tendsto (fun p : ℝ × ℝ => edge p.2) l (𝓝[rightSide] (edge x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(ce.tendsto x).comp tendsto_snd,.of_forall fun _ =>
      by simp [rightSide,edge]⟩
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0:ℝ))
    (f := fun e t => f (e+edge t)) (f' := fun e t => g (e+edge t))
    (g' := fun t => g (edge t)) ?_ ?_ ?_
  · apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε hε
    have a := (cg _ (edge_slit hx)).tendsto
    have b := (a.comp k).dist (a.comp h)
    rw [dist_self] at b
    exact b.eventually (gt_mem_nhds hε)
  · filter_upwards [(show Tendsto Prod.fst l (𝓝[>] 0) from
      tendsto_fst).eventually self_mem_nhdsWithin] with p hp using diff p.1 hp p.2
  · filter_upwards [lt_mem_nhds hx] with t ht
    apply (cf _ (edge_slit ht)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).add_const (edge t)
    · filter_upwards [self_mem_nhdsWithin] with e he
      simpa [rightSide,edge] using (mem_Ioi.mp he).le

/-- Derivative of the argument along the imaginary boundary. -/
def beta : ℂ := -I/2

/-- Second derivative expressed through the modified Bessel equation. -/
def acceleration (z : ℂ) :=
  ((4*z^2-(y:ℂ)^2)*continuation y z-z*speed y z)/z^2

private lemma chain {f g : ℂ → ℂ} (d : ∀ z : ℂ, 0 < z.re → HasDerivAt f (g z) z)
    (e : ℝ) (he : 0 < e) (x : ℝ) :
    HasDerivAt (fun t => f (e+edge t)) (g (e+edge x)*beta) x := by
  have a : HasDerivAt (fun t => (e:ℂ)+edge t) beta x := by
    apply ((((dreal x).div_const 2).const_mul (-I)).const_add (e:ℂ)).congr_deriv
    unfold beta
    ring
  exact (d _ (by simpa [edge] using he : 0 < ((e:ℂ)+edge x).re)).comp x a

lemma edge_equation (hy : y ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => continuation y (edge t)) (speed y (edge x)*beta) x ∧
    HasDerivAt (fun t => speed y (edge t)) (acceleration y (edge x)*beta) x := by
  have h (z : ℂ) (hz : 0 < z.re) :
      HasDerivAt (continuation y) (speed y z) z ∧
      HasDerivAt (speed y) (acceleration y z) z := by
    have o : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re := continuous_re.continuousAt.eventually (lt_mem_nhds hz)
    obtain ⟨a,b⟩ := equation y hy hz
    rw [kernel_eq y hy hz,speed_eq y hy hz] at b
    rw [speed_eq y hy hz] at a
    exact ⟨a.congr_of_eventuallyEq (o.mono fun _ hw => (kernel_eq y hy hw).symm),
      b.congr_of_eventuallyEq (o.mono fun _ hw => (speed_eq y hy hw).symm)⟩
  refine ⟨to_edge (fun _ hz => continuation_cont y hz)
    (fun _ hz => (speed_cont y hz).mul_const beta)
    (chain (fun z hz => (h z hz).1)) hx,
    to_edge (g := fun z => acceleration y z * beta) (fun _ hz => speed_cont y hz) ?_
      (chain (fun z hz => (h z hz).2)) hx⟩
  intro z hz
  exact (((((continuousWithinAt_id.pow 2).const_mul 4).sub_const _).mul
    (continuation_cont y hz)).sub (continuousWithinAt_id.mul (speed_cont y hz)) |>.div
    (continuousWithinAt_id.pow 2) (pow_ne_zero _ (slitPlane_ne_zero hz))).mul_const _

end Cosmology.Inflation.Massive.Schlafli
