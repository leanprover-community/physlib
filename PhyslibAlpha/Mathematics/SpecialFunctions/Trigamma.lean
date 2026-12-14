/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Tactic.LinearCombination

/-!
# Trigamma in the right half-plane

Differentiate the digamma reflection identity away from its poles.

## i. Overview

The real part of the trigamma function controls the response of a Gamma quotient
to an imaginary displacement. Working on the open strip keeps both reflected arguments
in the domain of holomorphy of the Gamma function.

## ii. Key results

- `trigamma_conj` commutes complex conjugation with the trigamma function.
- `trigamma_one_sub_add` gives the reflection formula on the open unit strip.

## iii. Table of contents

- A. The derivative of digamma
- B. Reflection on the unit strip

## iv. References

- Derived from `Complex.digamma_one_sub` in Mathlib.
-/

open Complex
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Complex

/-!
## A. The derivative of digamma
-/

/-- The trigamma function, defined as the complex derivative of the digamma function. -/
def trigamma (z : ℂ) := deriv digamma z

lemma analyticAt_Gamma_of_re_pos {z : ℂ} (h : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hg : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} :=
    fun _ hw => (hasDerivAt_Gamma_of_re_pos hw).differentiableAt.differentiableWithinAt
  exact hg.analyticAt (ho.mem_nhds h)

lemma hasDerivAt_digamma_of_re_pos {z : ℂ} (h : 0 < z.re) : HasDerivAt digamma (trigamma z) z := by
  have hd := (analyticAt_Gamma_of_re_pos h).deriv.differentiableAt
  exact (hd.div (hasDerivAt_Gamma_of_re_pos h).differentiableAt
    (Gamma_ne_zero_of_re_pos h)).hasDerivAt

lemma trigamma_conj (z : ℂ) : trigamma (conj z) = conj (trigamma z) := by
  have e : conj ∘ Gamma ∘ conj = Gamma := by funext x; simp [Gamma_conj]
  have p : conj ∘ digamma ∘ conj = digamma := by
    funext x
    have d := congrFun (deriv_conj_conj (f := Gamma)) x
    rw [e] at d
    simp only [Function.comp_apply] at d
    simp only [Function.comp_apply, digamma_def, logDeriv_apply, map_div₀, Gamma_conj,
      starRingEnd_self_apply, ← d]
  have g := congrFun (deriv_conj_conj (f := digamma)) (conj z)
  rw [p] at g
  simpa only [trigamma, Function.comp_apply, starRingEnd_self_apply] using g

/-!
## B. Reflection on the unit strip
-/

open Real (pi)

/-- Reflection formula for the trigamma function in the critical strip. -/
lemma trigamma_one_sub_add {z : ℂ} (h : 0 < z.re) (hl : z.re < 1) :
    trigamma (1 - z) + trigamma z = (pi : ℂ)^2 / sin (pi * z)^2 := by
  have ne {w : ℂ} (a : 0 < w.re) (b : w.re < 1) (n : ℤ) : w ≠ n := by
    intro eq
    rw [eq, intCast_re] at a b
    have a' : (0 : ℤ) < n := by exact_mod_cast a
    have b' : n < (1 : ℤ) := by exact_mod_cast b
    omega
  have hn : sin (pi * z) ≠ 0 := by
    intro he
    obtain ⟨n, he⟩ := sin_eq_zero_iff.mp he
    rw [mul_comm] at he
    exact ne h hl n (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_pos.ne') he)
  have hd : HasDerivAt cot (-1 / sin (pi * z)^2) (pi * z) := by
    apply ((hasDerivAt_cos _).div (hasDerivAt_sin _) hn).congr_deriv
    congr 1
    linear_combination -(sin_sq_add_cos_sq (pi * z))
  have f := (hasDerivAt_id' z).const_mul (pi : ℂ)
  have g := (hasDerivAt_digamma_of_re_pos h).add ((hd.comp z f).const_mul (pi : ℂ))
  have u := (hasDerivAt_digamma_of_re_pos (z := 1 - z) (by simp; linarith)).comp z
    ((hasDerivAt_id' z).const_sub 1)
  have e := u.unique (g.congr_of_eventuallyEq (f₁ := fun w => digamma (1 - w)) (by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h hl)] with w hw
    exact digamma_one_sub (ne hw.1 hw.2)))
  simp only [mul_one] at e
  linear_combination -e

end Complex
