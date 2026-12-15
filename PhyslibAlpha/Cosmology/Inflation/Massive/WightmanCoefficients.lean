/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Remainder
public import PhyslibAlpha.QFT.Wightman.Soft
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Principal-series Wightman coefficients

Separate the time-ratio and momentum-dependent terms of the greater function.

## i. Overview

Take `M = 9/4 + m²` with `m > 0`. The two diagonal products depend only on
the time ratio after removing the universal time power. The interference
term contains the entire momentum dependence of the reduced approximation.

## ii. Key results

- `late_norm` and `late_low` give the diagonal weights.
- `coherence` retains the relative Gamma phase of the two amplitudes.
- `split` gives the four terms for the greater ordering, conjugating the
  **second** endpoint. Swapping endpoints reverses the ordering.

## iii. Table of contents

- A. Branch weights and interference

## iv. References

Uses the coefficients derived in `Massive.Schlafli.Kernel`.
-/

open Complex Filter Set QFT.Wightman
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Wightman

/-!
## A. Branch weights and interference
-/

open Schlafli

/-- Amplitude suppression of the second late-time power. -/
def decay (m : ℝ) := Real.exp (-(Real.pi*m))

/-- Weight of the positive imaginary power in the reduced mode. -/
def thermal (m : ℝ) := 1/(2*m*(1-decay m^2))

/-- Relative phase with powers measured in units of `-k t`. -/
def relativePhase (m : ℝ) := (2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))

private lemma imag_gamma (x : ℝ) (hx : 0 < x) :
    normSq (Gamma (-ix x)) = Real.pi/(x*Real.sinh (Real.pi*x)) := by
  have hn : -ix x ≠ 0 := by
    intro h;have := congrArg im h;simp [ix,hx.ne'] at this
  have h := Gamma_mul_Gamma_one_sub (ix x)
  rw [show 1-ix x = -ix x+1 by ring,Gamma_add_one _ hn,
    show (Real.pi:ℂ)*ix x = ↑(Real.pi*x)*I by simp [ix,mul_assoc],
    Complex.sin_mul_I,← ofReal_sinh] at h
  have e : -ix x = conj (ix x) := by simp [ix]
  rw [e,Gamma_conj,normSq_conj]
  apply ofReal_injective
  rw [← mul_conj,← Gamma_conj,← e,ofReal_div,ofReal_mul]
  apply mul_left_cancel₀ hn
  rw [show -ix x * (Gamma (ix x) * Gamma (-ix x)) = Gamma (ix x)*(-ix x*Gamma (-ix x)) by ring,h]
  unfold ix
  simp only [div_eq_mul_inv,mul_inv,inv_I]
  field_simp [ofReal_ne_zero.mpr hx.ne']

private lemma sh_scaled (x : ℝ) :
    Real.sinh (Real.pi*x) = Real.exp (Real.pi*x)/2*(1-decay x^2) := by
  unfold decay
  rw [Real.sinh_eq,Real.exp_neg]
  field_simp

private lemma pow_unit (x : ℝ) : normSq ((2:ℂ)^(-ix x)) = 1 := by
    rw [normSq_eq_norm_sq, ← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2)]
    simp [ix]

private lemma exp_norm (x : ℝ) :
  normSq (Complex.exp ((Real.pi:ℂ)*x/2-I*Real.pi/4)) = Real.exp (Real.pi*x) := by
    rw [normSq_eq_norm_sq,norm_exp,← Real.exp_nat_mul]
    congr 1
    norm_num
    ring

/-- Unsuppressed diagonal weight. -/
lemma late_norm (m : ℝ) (hm : 0 < m) : normSq (late m) = thermal m := by
  have hs : normSq S = Real.pi := by rw [S,normSq_ofReal,← sq,Real.sq_sqrt Real.pi_pos.le]
  unfold late thermal
  rw [normSq_div,normSq_mul,normSq_mul,exp_norm,imag_gamma m hm,
    pow_unit,normSq_mul,hs,normSq_ofNat,sh_scaled]
  field_simp [Real.pi_ne_zero]

private lemma late_ratio (m : ℝ) (hm : 0 < m) :
    late m = late (-m) * (↑(Real.exp (Real.pi*m))*relativePhase m) := by
  have hg : Gamma (ix m) ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have := congrArg im he
    simp [ix,hm.ne'] at this
  have a : ix (-m) = -ix m := by simp [ix]
  have b : (2:ℂ)^ix m * (2:ℂ)^(-2*ix m) = (2:ℂ)^(-ix m) := by
    rw [← cpow_add _ _ (by norm_num)];congr 1;ring
  have c : Complex.exp ((Real.pi:ℂ)*(-m:ℝ)/2-I*Real.pi/4)*↑(Real.exp (Real.pi*m)) =
      Complex.exp ((Real.pi:ℂ)*m/2-I*Real.pi/4) := by
    rw [ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
  rw [late,late,relativePhase,a,neg_neg,← c,← b]
  field_simp

/-- The ratio between the two diagonal weights is the squared Boltzmann amplitude. -/
lemma late_low (m : ℝ) :
    normSq (late (-m)) = decay m^2*normSq (late m) := by
  simp only [late,normSq_div,normSq_mul,pow_unit,exp_norm]
  rw [show -ix (-m) = conj (-ix m) by simp [ix],Gamma_conj,normSq_conj,
    mul_neg,decay,Real.exp_neg]
  field_simp

/-- The difference of the diagonal weights fixes the commutator normalization. -/
lemma diagonal_difference (m : ℝ) (hm : 0 < m) :
    normSq (late m) - normSq (late (-m)) = 1 / (2*m) := by
  have hd : decay m < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.pi_pos hm))
  have hn : 0 < 1 - decay m^2 := by
    nlinarith [show 0 < decay m from Real.exp_pos _]
  rw [late_low, late_norm m hm, thermal]
  field_simp

/-- Off-diagonal product, including its phase. -/
lemma coherence (m : ℝ) (hm : 0 < m) :
    conj (late (-m))*late m = ↑(decay m*thermal m)*relativePhase m := by
  conv_lhs => rhs; rw [late_ratio m hm]
  rw [← mul_assoc,mul_comm (conj _),mul_conj,late_low,late_norm m hm,
    ofReal_mul,ofReal_pow,ofReal_mul]
  have e : (decay m:ℂ)*↑(Real.exp (Real.pi*m))=1 := by
    rw [← ofReal_mul,decay,← Real.exp_add,neg_add_cancel,Real.exp_zero,ofReal_one]
  linear_combination (decay m:ℂ)*thermal m*relativePhase m*e

/-- Diagonal terms for the greater ordering. -/
def localPart (m x y : ℝ) : ℂ :=
  thermal m * ((↑(x/y):ℂ)^ix m + (decay m:ℂ)^2 * (↑(y/x):ℂ)^ix m)

/-- Cross terms, invariant under exchange of the two times. -/
def nonlocalPart (k m x y : ℝ) : ℂ :=
  let p := Gamma (-ix m)/Gamma (ix m) * (↑(k^2*x*y/4:ℝ):ℂ)^ix m
  (decay m:ℂ)*thermal m*(p+conj p)

/-- Reduced greater kernel with all four late-time products. -/
def reducedGreater (k m x y : ℝ) := localPart m x y + nonlocalPart k m x y

private lemma real_conj {z : ℂ} {x : ℝ} (hx : 0 < x) :
    conj ((x:ℂ)^z) = (x:ℂ)^(conj z) := by
  rw [cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hx.le,Real.pi_ne_zero.symm]),conj_ofReal]

private lemma reduced {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    leading m b * conj (leading m a) =
    thermal m * ((↑(b/a):ℂ)^ix m + (decay m:ℂ)^2 * (↑(a/b):ℂ)^ix m) +
      (decay m:ℂ)*thermal m*
        (relativePhase m * (↑(a*b):ℂ)^ix m + conj (relativePhase m * (↑(a*b):ℂ)^ix m)) := by
  have c := coherence m hm
  have d := congrArg conj c
  simp only [map_mul,starRingEnd_self_apply,conj_ofReal] at d
  have j (y : ℝ) : late y * conj (late y) = (normSq (late y):ℂ) := mul_conj _
  have r : conj (ix m) = -ix m := by simp [ix]
  rw [leading,leading,map_add,map_mul,map_mul,real_conj ha,real_conj ha,
    ofReal_mul,mul_cpow_ofReal_nonneg ha.le hb.le,ofReal_div,ofReal_div,
    div_cpow_ofReal_nonneg hb.le ha.le,div_cpow_ofReal_nonneg ha.le hb.le,
    map_mul,map_mul,real_conj ha,real_conj hb]
  simp only [show ix (-m) = -ix m by simp [ix],map_neg,r,neg_neg,cpow_neg,div_eq_mul_inv]
  have t := j m
  have u := j (-m)
  rw [late_low,late_norm m hm,ofReal_mul,ofReal_pow] at u
  rw [late_norm m hm] at t
  rw [ofReal_mul] at c d
  linear_combination (b:ℂ)^ix m*((a:ℂ)^ix m)⁻¹*t + (a:ℂ)^ix m*((b:ℂ)^ix m)⁻¹*u +
    (a:ℂ)^ix m*(b:ℂ)^ix m*c + ((a:ℂ)^ix m)⁻¹*((b:ℂ)^ix m)⁻¹*d

private lemma phase {k m x y : ℝ} (hk : 0 < k) (hx : x < 0) (hy : y < 0) :
    relativePhase m * (↑((-k*x)*(-k*y)):ℂ)^ix m =
      Gamma (-ix m)/Gamma (ix m) * (↑(k^2*x*y/4:ℝ):ℂ)^ix m := by
  have p : 0 < k^2*x*y := by
    rw [mul_assoc]
    exact mul_pos (sq_pos_of_pos hk) (mul_pos_of_neg_of_neg hx hy)
  rw [relativePhase,show -k*x*(-k*y) = k^2*x*y by ring,ofReal_div,
    div_cpow_ofReal_nonneg p.le (by norm_num), show (4:ℝ) = 2*2 by norm_num,
    ofReal_mul 2 2, mul_cpow_ofReal_nonneg zero_le_two zero_le_two,ofReal_ofNat,
    show -2*ix m = -(ix m + ix m) by ring,cpow_neg,cpow_add _ _ (by norm_num)]
  ring

/-- The four terms with the powers of momentum combined on their principal branch. -/
lemma split {k m x y : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : x < 0) (hy : y < 0) :
    scaledPair (leading m) k (x,y) = reducedGreater k m x y := by
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx
  have q := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hy
  have e : -k*y/(-k*x) = y/x := by field_simp
  have f : -k*x/(-k*y) = x/y := by field_simp
  change leading m (-k*x) * conj (leading m (-k*y)) = _
  rw [reduced hm q p, phase hk hy hx, e, f, show k^2*y*x = k^2*x*y by ring]
  rfl

/-- Passing to the lesser ordering leaves the oscillatory cross term unchanged. -/
lemma nonlocalPart_swap (k m x y : ℝ) :
    nonlocalPart k m y x = nonlocalPart k m x y := by
  unfold nonlocalPart
  rw [show k^2*y*x = k^2*x*y by ring]

lemma reducedGreater_swap {k m x y : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : x < 0) (hy : y < 0) :
    reducedGreater k m y x = conj (reducedGreater k m x y) := by
  rw [← split hk hm hx hy, ← split hk hm hy hx]
  simp [scaledPair, mul_comm]

end Cosmology.Inflation.Massive.Wightman
