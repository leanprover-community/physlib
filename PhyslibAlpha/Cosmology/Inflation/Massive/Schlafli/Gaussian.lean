/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Saddle

/-!
# Gaussian comparison for the Schläfli integral

## i. Overview

The coordinate `u = s − 1/s` reduces the comparison integral to the ordinary
complex Gaussian. The original kernel uses the coordinate `t = s²`.

## ii. Key results

- `comparison` bounds the difference by a constant divided by `‖z‖`.

## iii. Table of contents

- A. The comparison integral
- B. The original kernel

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli.Saddle

/-!
## A. The comparison integral
-/

/-- Change of variable that makes the phase quadratic. -/
def u (s : ℝ) := s-1/s

/-- Gaussian contribution from the positive half-line. -/
def g (z : ℂ) := exp (-z*2)*((Real.pi/z)^(1/2:ℂ)/2)
variable (m : ℝ) {z : ℂ}

private lemma inj : InjOn u (Ioi 1) := by
  intro x hx y hy e
  have xp := zero_lt_one.trans hx
  have yp := zero_lt_one.trans hy
  unfold u at e
  rcases le_total x y with h|h
  · linarith [one_div_le_one_div_of_le xp h]
  · linarith [one_div_le_one_div_of_le yp h]

private lemma img : u '' Ioi 1 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact sub_pos.mpr ((div_le_self zero_le_one (mem_Ioi.mp hs).le).trans_lt hs)
  · intro hx
    have p : 1 ≤ x+1 := by linarith [mem_Ioi.mp hx]
    have b : ContinuousOn u (Icc 1 (x+1)) :=
      continuousOn_id.sub (continuousOn_const.div continuousOn_id
        fun _ hs => (zero_lt_one.trans_le hs.1).ne')
    have c : x ∈ Icc (u 1) (u (x+1)) := by
      unfold u
      exact ⟨by simpa using (mem_Ioi.mp hx).le, by linarith [div_le_self zero_le_one p]⟩
    obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc p b c
    refine ⟨s,lt_of_le_of_ne hs.1 ?_,rfl⟩
    intro e
    simp [← e,u] at hx

private lemma ud (s : ℝ) (hs : s ∈ Ioi 1) :
    HasDerivWithinAt u (1+1/s^2) (Ioi 1) s := by
  have d := hasDerivAt_id' s
  apply HasDerivAt.hasDerivWithinAt
  apply (d.sub ((hasDerivAt_const s (1:ℝ)).div d (zero_lt_one.trans hs).ne')).congr_deriv
  ring

private lemma g_eq (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ => (1+1/(s:ℂ)^2)*E z s) (Ioi 1) ∧
    (∫ s in Ioi (1:ℝ), (1+1/(s:ℂ)^2)*E z s) = g z := by
  let f (x : ℝ) := exp (-z*2)*exp (-z*(x:ℂ)^2)
  have i : IntegrableOn f (Ioi 0) := ((integrable_cexp_neg_mul_sq hz).const_mul _).integrableOn
  have e : (∫ x in Ioi (0:ℝ), f x) = g z := by
    unfold f g
    rw [integral_const_mul,integral_gaussian_complex_Ioi hz]
  rw [← img,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi ud inj] at i
  rw [← img,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi ud inj] at e
  have h (s : ℝ) (hs : s ∈ Ioi 1) : |1+1/s^2| • f (u s) = (1+1/(s:ℂ)^2)*E z s := by
    have n := ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
    rw [abs_of_nonneg (by positivity),real_smul]
    unfold f E u freq
    push_cast
    rw [← exp_add]
    congr 2
    field_simp
    ring
  exact ⟨i.congr ((ae_restrict_mem measurableSet_Ioi).mono h),
    (setIntegral_congr_fun measurableSet_Ioi h).symm.trans e⟩

/-!
## B. The original kernel
-/

private lemma sq_inj : InjOn (fun s : ℝ => s^2) (Ioi 1) := by
  intro x hx y hy e
  nlinarith [mem_Ioi.mp hx,mem_Ioi.mp hy]

private lemma sq_img : (fun s : ℝ => s^2) '' Ioi 1 = Ioi 1 := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact one_lt_pow₀ (mem_Ioi.mp hs) (by norm_num)
  · intro hx
    have p := zero_lt_one.trans hx
    refine ⟨Real.sqrt x,?_,Real.sq_sqrt p.le⟩
    change 1 < Real.sqrt x
    nlinarith [Real.sq_sqrt p.le,Real.sqrt_nonneg x,mem_Ioi.mp hx]

private lemma sq_d (s : ℝ) (_ : s ∈ Ioi 1) :
    HasDerivWithinAt (fun s : ℝ => s^2) (2*s) (Ioi 1) s := by
  apply HasDerivAt.hasDerivWithinAt
  apply ((hasDerivAt_id' s).pow 2).congr_deriv
  simp

private lemma trans (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ => (s:ℂ)^a m*E z s) (Ioi 1) ∧
    (∫ s in Ioi (1:ℝ), (s:ℂ)^a m*E z s) = half m z/2 := by
  let f (x : ℝ) := modeTerm m 0 z x/2
  have i : IntegrableOn f (Ioi 1) := (mode_int m 0 hz).div_const _
  have e : (∫ x in Ioi (1:ℝ), f x) = half m z/2 := by
    unfold f
    rw [integral_div,← mode_zero]; rfl
  rw [← sq_img,integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi sq_d sq_inj] at i
  rw [← sq_img,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi sq_d sq_inj] at e
  have h (s : ℝ) (hs : s ∈ Ioi 1) : |2*s| • f (s^2) = (s:ℂ)^a m*E z s := by
    have p := zero_lt_one.trans hs
    have n := ofReal_ne_zero.mpr p.ne'
    rw [abs_of_nonneg (by positivity),real_smul]
    unfold f modeTerm E a
    rw [ofReal_mul,ofReal_ofNat,ofReal_pow,sq (s:ℂ),mul_cpow_ofReal_nonneg p.le p.le,
      cpow_sub _ _ n,cpow_one,show 2*ix m = ix m + ix m by ring,
      cpow_sub _ _ n,cpow_one,cpow_add _ _ n,pow_zero]
    field_simp
  exact ⟨i.congr ((ae_restrict_mem measurableSet_Ioi).mono h),
    (setIntegral_congr_fun measurableSet_Ioi h).symm.trans e⟩

lemma comparison (hz : 0 < z.re) : ‖z*(kernel m z - g z)‖ ≤ majorant m := by
  obtain ⟨i,e⟩ := trans m hz
  obtain ⟨j,f⟩ := trans (-m) hz
  obtain ⟨l,w⟩ := g_eq hz
  have h : IntegrableOn (fun s : ℝ => A m s*E z s) (Ioi 1) := by
    apply ((i.add j).sub l).congr
    filter_upwards with s
    simp [A,sub_mul,add_mul]
  have b := residual m hz h
  simp only [A,sub_mul,add_mul ((_:ℂ)^a m)] at b
  have r : IntegrableOn (fun s : ℝ => (s:ℂ)^a m*E z s + (s:ℂ)^a (-m)*E z s) (Ioi 1) := i.add j
  rw [integral_sub r l,integral_add i j,e,f,w,← add_div] at b
  exact b
end Cosmology.Inflation.Massive.Schlafli.Saddle
