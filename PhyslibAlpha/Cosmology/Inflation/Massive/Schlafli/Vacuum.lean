/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Gaussian
public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Real

/-!
# Incoming wave on the real-time boundary

## i. Overview

At fixed positive argument the Gaussian comparison survives the Abel
limit. The principal square root in the Gaussian supplies the phase that
cancels the phase of the Schläfli prefactor.

## ii. Key results

- `gaussian` identifies the outgoing plane wave.
- `field` proves the field limit at early times.

## iii. Table of contents

- A. The Gaussian on the ray
- B. The incoming field normalization

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. The Gaussian on the ray
-/

open Saddle

variable {x k m t : ℝ}

private lemma radicand (hx : 0 < x) : (Real.pi:ℂ) / edge x = ↑(Real.pi*2/x)*I := by
  have n := ofReal_ne_zero.mpr hx.ne'
  unfold edge
  push_cast
  field_simp [I_ne_zero]
  ring_nf
  simp [I_sq]

lemma estimate (hm : m ≠ 0) (hx : 0 < x) :
    x/2 * ‖outgoing m x - factor*Saddle.g (edge x)‖ ≤ ‖factor‖ * majorant m := by
  have n : edge x ≠ 0 := by simp [edge,hx.ne']
  have b : (Real.pi:ℂ) / edge x ∈ slitPlane := by
    rw [radicand hx]
    apply mem_slitPlane_iff.mpr
    right
    simpa using (by positivity : (Real.pi*2/x:ℝ) ≠ 0)
  have w : Tendsto (fun e : ℝ => (e:ℂ) + edge x) (𝓝[>] 0) (𝓝 (edge x)) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).add_const (edge x)
  have h : Tendsto (fun e : ℝ => Saddle.g (e + edge x)) (𝓝[>] 0) (𝓝 (Saddle.g (edge x))) :=
    (w.neg.mul_const 2).cexp.mul
      (((tendsto_const_nhds.div w n).cpow tendsto_const_nhds b).div_const 2)
  rw [show x/2 = ‖edge x‖ by simp [edge,abs_of_pos hx]]
  apply le_of_tendsto (w.norm.mul (((outgoing_abel m hm x hx).sub (h.const_mul factor)).norm))
  filter_upwards [self_mem_nhdsWithin] with e he
  have p : 0 < ((e:ℂ)+edge x).re := by simpa [edge] using (mem_Ioi.mp he)
  rw [← mul_sub,norm_mul,mul_left_comm,← norm_mul]
  exact mul_le_mul_of_nonneg_left (comparison m p) (norm_nonneg _)

private lemma sqrt_real {r : ℝ} (h : 0 < r) :
    (r:ℂ)^(1/2:ℂ) = (Real.sqrt r:ℂ) := by
  rw [Real.sqrt_eq_rpow,ofReal_cpow h.le]
  push_cast
  rfl

lemma gaussian (hx : 0 < x) :
    factor*Saddle.g (edge x) = exp (ix x)/(Real.sqrt (2*x):ℂ) := by
  have hp : 0 < Real.pi*2/x := by positivity
  have u : (↑(Real.pi*2/x):ℂ).arg + I.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_ofReal_of_nonneg hp.le,arg_I]
    constructor <;> linarith [Real.pi_pos]
  have d : Real.sqrt (Real.pi*2/x) = Real.sqrt Real.pi * 2 / Real.sqrt (2*x) := by
    rw [show Real.pi*2/x = Real.pi*2^2/(2*x) by field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq (by norm_num)]
  rw [factor,Saddle.g,radicand hx,mul_cpow u,sqrt_real hp,d,
      cpow_def_of_ne_zero I_ne_zero,log_I, show -(edge x)*2 = ix x by unfold edge ix;ring]
  unfold S
  push_cast
  have b := ofReal_ne_zero.mpr (by positivity : Real.sqrt Real.pi ≠ 0)
  have c := ofReal_ne_zero.mpr (by positivity : Real.sqrt (2*x) ≠ 0)
  field_simp
  rw [← exp_add,← exp_zero]
  congr 1
  ring

/-- Signed incoming amplitude after division by conformal time. -/
def incomingNorm (k : ℝ) : ℂ := -1/(Real.sqrt (2*k):ℂ)

/-!
## B. The incoming field normalization
-/

private lemma power_ratio (ht : t < 0) :
    power (3/2) t / (t:ℂ) = -(Real.sqrt (-t):ℂ) := by
  have p := neg_pos.mpr ht
  have n := ofReal_ne_zero.mpr ht.ne
  rw [power,show (3/2:ℂ)=1+(1/2) by norm_num,
    cpow_add _ _ (ofReal_ne_zero.mpr p.ne'),cpow_one,sqrt_real p,ofReal_neg]
  field_simp

private lemma normalize (hk : 0 < k) (ht : t < 0) :
    power (3/2) t / (t:ℂ) * exp (ix k*t) *
      (factor*Saddle.g (edge (-k*t))) = incomingNorm k := by
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  have e : exp (ix k*t)*exp (ix (-k*t))=1 := by
    rw [← exp_add,show ix k*t+ix (-k*t)=0 by unfold ix;push_cast;ring,exp_zero]
  have n := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ht)).ne'
  have c := ofReal_ne_zero.mpr (by positivity : Real.sqrt (2*k) ≠ 0)
  rw [power_ratio ht,gaussian p,show 2*(-k*t)=2*k*(-t) by ring,
    Real.sqrt_mul (by positivity),ofReal_mul,mul_assoc,mul_div_assoc',e,incomingNorm]
  field_simp

/-- Explicit error bound on the normalized mode for every negative time. -/
lemma field_bound (hk : 0 < k) (hm : m ≠ 0) (ht : t < 0) :
    ‖mode k m t/t * exp (ix k*t) - incomingNorm k‖ ≤
      (2*‖factor‖*majorant m/k) / Real.sqrt (-t) := by
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  have l := estimate hm p
  have q : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have e : ‖exp (ix k*t)‖ = 1 := by rw [norm_exp];simp [ix]
  rw [← normalize hk ht,mode,
    show ∀ u v : ℂ, u*v/(t:ℂ)*exp (ix k*t)=u/t*exp (ix k*t)*v from fun _ _ => by ring,
    ← mul_sub,power_ratio ht,norm_mul,norm_mul,norm_neg,norm_real,
    Real.norm_eq_abs,abs_of_pos q,e,mul_one,le_div_iff₀ q,le_div_iff₀ hk]
  rw [show ∀ r : ℝ, Real.sqrt (-t)*r*Real.sqrt (-t)*k=(-t)*r*k from fun _ => by
    rw [show ∀ r : ℝ, Real.sqrt (-t)*r*Real.sqrt (-t) = Real.sqrt (-t)^2*r from fun _ => by ring,
      Real.sq_sqrt (neg_pos.mpr ht).le]]
  linarith

/-- Positive-frequency Minkowski data in the asymptotic past. -/
lemma field (hk : 0 < k) (hm : m ≠ 0) :
    Tendsto (fun t : ℝ => mode k m t/t * exp (ix k*t)) atBot (𝓝 (incomingNorm k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop).const_div_atTop
      (2*‖factor‖*majorant m/k))
  filter_upwards [eventually_lt_atBot 0] with t ht using field_bound hk hm ht

end Cosmology.Inflation.Massive.Schlafli
