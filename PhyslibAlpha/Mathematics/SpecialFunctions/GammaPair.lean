/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import PhyslibAlpha.Mathematics.SpecialFunctions.Trigamma

/-!
# Gamma factors with opposite imaginary shifts

Compute the first two derivatives of a normalized product of Gamma functions.

## i. Overview

For Re z > 0, imaginary displacements preserve the half-plane where Γ is regular
and nonzero. Pairing shifts of opposite sign makes the even dependence explicit.
Multiplying by the corresponding pair at the conjugate argument gives a real
function of the real displacement and retains a complex extension near the axis.

## ii. Key results

- `hasDerivAt_pair` gives the derivative in terms of a difference of digamma values.
- `product_derivatives_zero` evaluates the quadratic response using trigamma.
- `contDiffAt_pair` gives regularity at every real displacement.

## iii. Table of contents

- A. Opposite shifts

## iv. References

- Mathlib, `Complex.hasDerivAt_Gamma_of_re_pos` and `Complex.digamma_def`.
-/

open Complex
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Complex.GammaPair

/-!
## A. Opposite shifts
-/

/-- Displace a Gamma argument by ix/2. -/
def shiftArgument (z x : ℂ) := z + x * (I / 2)
/-- Pair the two opposite shifts of one Gamma factor. -/
def pair (z x : ℂ) := Gamma z ^ 2 / (Gamma (shiftArgument z x) * Gamma (shiftArgument z (-x)))
/-- Logarithmic derivative of the paired factor with respect to the displacement. -/
def logSlope (z x : ℂ) := (digamma (shiftArgument z (-x)) - digamma (shiftArgument z x)) * (I / 2)

lemma hasDerivAt_Gamma_comp_shiftArgument {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    HasDerivAt (fun u => Gamma (shiftArgument z u))
      (Gamma (shiftArgument z x) * digamma (shiftArgument z x) * (I / 2)) (x : ℂ) := by
  have a : 0 < (shiftArgument z x).re := by simpa [shiftArgument]
  have d : HasDerivAt (shiftArgument z) (I / 2) (x : ℂ) := by
    simpa only [one_mul] using! (((hasDerivAt_id' (x : ℂ)).mul_const (I / 2)).const_add z)
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos a)]
  exact (hasDerivAt_Gamma_of_re_pos a).differentiableAt.hasDerivAt.comp _ d

lemma hasDerivAt_pair {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    HasDerivAt (pair z) (pair z x * logSlope z x) (x : ℂ) := by
  have u := hasDerivAt_Gamma_comp_shiftArgument h (-x)
  rw [ofReal_neg] at u
  have v := u.comp (x : ℂ) (hasDerivAt_id' (x : ℂ)).neg
  have hp := Gamma_ne_zero_of_re_pos (by simpa [shiftArgument] using h : 0 < (shiftArgument z x).re)
  have hn := Gamma_ne_zero_of_re_pos
    (by simpa [shiftArgument] using h : 0 < (shiftArgument z (-↑x)).re)
  apply ((hasDerivAt_const (x : ℂ) (Gamma z^2)).div
    ((hasDerivAt_Gamma_comp_shiftArgument h x).mul v)
    (mul_ne_zero hp hn)).congr_deriv
  simp only [pair, logSlope, Function.comp_apply, Pi.mul_apply]
  field_simp
  ring

lemma pair_zero {z : ℂ} (h : 0 < z.re) :
    pair z 0 = 1 ∧ logSlope z 0 = 0 ∧ HasDerivAt (logSlope z) (trigamma z / 2) 0 := by
  refine ⟨by simp [pair, shiftArgument, sq, Gamma_ne_zero_of_re_pos h], by simp [logSlope], ?_⟩
  have u : HasDerivAt (shiftArgument z) (I / 2) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℂ)).mul_const (I / 2)).const_add z)
  have e := hasDerivAt_digamma_of_re_pos h
  have b : HasDerivAt (fun x => digamma (shiftArgument z x)) (trigamma z * (I / 2)) 0 := by
    have hd : HasDerivAt digamma (trigamma z) (shiftArgument z 0) := by
      simpa [shiftArgument] using e
    exact hd.comp 0 u
  have d := b
  rw [← neg_zero] at d
  apply (((d.comp 0 (hasDerivAt_id' (0 : ℂ)).neg).sub b).mul_const (I / 2)).congr_deriv
  ring_nf
  rw [I_sq]
  ring

/-- Multiply the shifted pairs at conjugate arguments. On the real axis this
gives the squared modulus of the normalized pair. -/
def product (z x : ℂ) := pair z x * pair (conj z) x
/-- Derivative of the paired product with respect to the displacement. -/
def changeRate (z x : ℂ) := product z x * (logSlope z x + logSlope (conj z) x)

lemma hasDerivAt_product {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    HasDerivAt (product z) (changeRate z x) (x : ℂ) := by
  apply ((hasDerivAt_pair h x).mul (hasDerivAt_pair (z := conj z) h x)).congr_deriv
  unfold changeRate product
  ring

/-- At zero displacement the first derivative vanishes and the second is Re ψ₁(z). -/
lemma product_derivatives_zero {z : ℂ} (h : 0 < z.re) :
    let R := fun l : ℝ => (product z l).re
    R 0 = 1 ∧ HasDerivAt R 0 0 ∧ HasDerivAt (deriv R) (trigamma z).re 0 := by
  intro R
  have a (x : ℝ) : HasDerivAt R (changeRate z x).re x := (hasDerivAt_product h x).real_of_complex
  obtain ⟨u, v, e⟩ := pair_zero h
  obtain ⟨w, r, f⟩ := pair_zero (z := conj z) h
  have b := hasDerivAt_product h 0
  rw [ofReal_zero] at b
  have g := b.mul (e.add f)
  have k : HasDerivAt (changeRate z) (↑(trigamma z).re : ℂ) (↑(0 : ℝ)) := by
    rw [ofReal_zero]
    apply g.congr_deriv
    simp [product, changeRate, u, v, w, r, trigamma_conj]
    apply Complex.ext <;> simp; ring
  have he : deriv R = fun x : ℝ => (changeRate z x).re := funext fun x => (a x).deriv
  rw [he]
  refine ⟨by simp [R, product, u, w], (a 0).congr_deriv ?_, k.real_of_complex⟩
  simp [changeRate, v, r]

lemma contDiffAt_pair {z : ℂ} (h : 0 < z.re) (x : ℝ) :
    ContDiffAt ℂ 2 (pair z) (↑x) := by
  have u {w : ℂ} (hw : 0 < w.re) : ContDiffAt ℂ 2 Gamma w :=
    (analyticAt_Gamma_of_re_pos hw).contDiffAt
  have hp : 0 < (shiftArgument z x).re := by simpa [shiftArgument] using h
  have hn : 0 < (shiftArgument z (-↑x)).re := by simpa [shiftArgument] using h
  have hm : ContDiff ℂ 2 (shiftArgument z) := contDiff_const.add (contDiff_id.mul contDiff_const)
  exact contDiffAt_const.div (((u hp).comp _ hm.contDiffAt).mul
    (((u hn).comp _ hm.contDiffAt).comp (x : ℂ) contDiffAt_id.neg))
    (mul_ne_zero (Gamma_ne_zero_of_re_pos hp) (Gamma_ne_zero_of_re_pos hn))

end Complex.GammaPair
