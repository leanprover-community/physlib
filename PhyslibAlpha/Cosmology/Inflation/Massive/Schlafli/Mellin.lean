/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Kernel
public import PhyslibAlpha.Mathematics.SpecialFunctions.SchlafliMixed

/-!
# Mellin moments of the massive Schläfli kernel

## i. Overview

Split the compactified radial integral at one half. Reflection reverses
the imaginary order. On the upper half the substitution `u = t/(1+t)`
gives the same half-integral used in the massive vacuum construction.

## ii. Key results

- `radial_eq_kernel` fixes the argument and exponential factor on the right half-plane.
- `mixed_kernel` evaluates a linearly weighted moment of the same kernel.

## iii. Table of contents

- A. Compactification of the two half-integrals
- B. Mellin transform and Abel boundary

## iv. References

- [DLMF 10.32.9](https://dlmf.nist.gov/10.32.E9), integral representation of K.
-/

open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. Compactification of the two half-integrals
-/

private def compact (m : ℝ) (z : ℂ) (u : ℝ) :=
  Complex.Schlafli.weight m u * exp (-(↑((Complex.Schlafli.scale u)⁻¹)*z))

private def chart (t : ℝ) := t/(1+t)
private def jac (t : ℝ) := 1/(1+t)^2

private lemma jacobian (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) :
    HasDerivWithinAt chart (jac t) (Ioi 1) t := by
  have h := zero_lt_one.trans (mem_Ioi.mp ht)
  apply HasDerivAt.hasDerivWithinAt
  apply ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) (by positivity)).congr_deriv
  unfold jac
  ring

private lemma injective : InjOn chart (Ioi 1) := by
  intro a ha b hb e
  have p := zero_lt_one.trans ha
  have q := zero_lt_one.trans hb
  unfold chart at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  linarith

private lemma image_chart : chart '' Ioi 1 = Ioo (1/2:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have a := mem_Ioi.mp ht
    have h : 0 < 1+t := by linarith
    exact ⟨(lt_div_iff₀ h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩
  · rintro ⟨ha,hb⟩
    have h := sub_pos.mpr hb
    refine ⟨x/(1-x),(lt_div_iff₀ h).mpr (by linarith),?_⟩
    unfold chart
    rw [show 1+x/(1-x)=1/(1-x) by field_simp;ring]
    field_simp

variable (m : ℝ) {z : ℂ}

private lemma weight_chart {t : ℝ} (ht : 0 < t) :
    (jac t:ℂ)*Complex.Schlafli.weight m (chart t) = (t:ℂ)^(ix m-1) := by
  have u : 0 < 1+t := by positivity
  have hu := ofReal_ne_zero.mpr u.ne'
  have a := ofReal_ne_zero.mpr ht.ne'
  have b : 1+(t:ℂ) ≠ 0 := by simpa using hu
  have h : ((↑(1+t:ℝ)):ℂ)^ix m ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu)
  rw [Complex.Schlafli.weight,
    show Complex.Schlafli.order m = ix m from rfl, chart, ofReal_div,
    show 1-(t:ℂ)/↑(1+t:ℝ)=↑(1:ℝ)/↑(1+t:ℝ) by
    push_cast;field_simp;ring,div_cpow_ofReal_nonneg ht.le u.le,
    div_cpow_ofReal_nonneg zero_le_one u.le,ofReal_one,one_cpow,
    cpow_sub _ _ hu,cpow_sub _ _ hu,cpow_one,cpow_neg,jac,ofReal_div,ofReal_pow,ofReal_one]
  field_simp

private lemma compact_chart {t : ℝ} (ht : 1 < t) (z : ℂ) :
    |jac t| • compact m z (chart t) =
      exp (-z) * (DampedMoment.kernel (ix m) (z/2) t * exp (-(z/2)/t)) := by
  have p := zero_lt_one.trans ht
  have h : 0 < jac t := by unfold jac; positivity
  rw [abs_of_pos h,real_smul,compact,← mul_assoc,weight_chart m p,DampedMoment.kernel]
  have a : -(↑((Complex.Schlafli.scale (chart t))⁻¹)*z) = -z + (-(z/2*t)+ -(z/2)/(t:ℂ)) := by
    have tp := ofReal_ne_zero.mpr p.ne'
    have hp : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+t ≠ 0)
    unfold Complex.Schlafli.scale chart
    push_cast
    rw [show 1-(t:ℂ)/(1+t)=1/(1+t) by field_simp;ring]
    field_simp
    ring
  rw [a,exp_add,exp_add]
  ring

private lemma upper (z : ℂ) :
    (∫ t in Ioo (1/2:ℝ) 1, compact m z t) = exp (-z)*half m (z/2) := by
  rw [← image_chart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi jacobian injective,
    half, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => compact_chart m ht z)

private lemma reflected (z : ℂ) :
    (∫ t in Ioo (0:ℝ) (1/2), compact m z t) = exp (-z)*half (-m) (z/2) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (1/2:ℝ)) (b := 1) (compact m z) 1
  rw [sub_self, show (1:ℝ)-1/2 = 1/2 by norm_num,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  rw [← h, ← upper]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  unfold compact Complex.Schlafli.weight Complex.Schlafli.scale Complex.Schlafli.order
  simp only [sub_sub_cancel, ofReal_sub, ofReal_one, ofReal_neg, neg_mul, neg_neg]
  rw [show 2*(1-t)*t=2*t*(1-t) by ring]
  ring

/-- The radial Mellin kernel is the exponentially weighted massive kernel.
The argument of the latter is half the radial variable. -/
lemma radial_eq_kernel (hz : 0 < z.re) :
    Complex.Schlafli.radial m z = exp (-z)*kernel m (z/2) := by
  have p : (0:ℝ) ≤ 1/2 := by norm_num
  have q : (1/2:ℝ) ≤ 1 := by norm_num
  have h : IntegrableOn (compact m z) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (Complex.Schlafli.integrableOn_radial m hz)
  change (1/2:ℂ)*(∫ t in Ioo (0:ℝ) 1, compact m z t) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc p q,
    setIntegral_union (s := Ioc (0:ℝ) (1/2)) (t := Ioc (1/2:ℝ) 1)
      (disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2 hy.1)) measurableSet_Ioc
      (h.mono_set (Ioc_subset_Ioc_right q)) (h.mono_set (Ioc_subset_Ioc_left p)),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, reflected, upper, kernel]
  ring

/-!
## B. Mellin transform and Abel boundary
-/

open Complex.Schlafli

/-- Absolute convergence and value of the linear moment along any ray
with positive real part. -/
lemma mixed_kernel {s : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    let f := fun x : ℝ => (1+z*x)*((x:ℂ)^(s-1)*(exp (-(z*x))*kernel m (z*x/2)))
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), f x) = continuedMixed s m z := by
  intro f
  have e : EqOn (fun x : ℝ => (1+z*x)*integrand s m z x) f (Ioi 0) := by
    intro x hx
    dsimp only [f]
    rw [integrand_eq, radial_eq_kernel m (by simpa using mul_pos hz (mem_Ioi.mp hx))]
  exact ⟨(integrableOn_mixed hs m hz).congr_fun e measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi e.symm).trans (mixedIntegral_eq hs m hz)⟩

/-- At fixed positive frequency, removing the tilt recovers the outgoing
mode with its Gaussian normalization and the extra radial exponential. -/
lemma radial_abel (hm : m ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => factor * radial m (2*((ε:ℂ)+edge x))) (𝓝[>] 0)
      (𝓝 (exp (ix x)*outgoing m x)) := by
  have a : Tendsto (fun ε : ℝ => (ε:ℂ)+edge x) (𝓝[>] 0) (𝓝 (edge x)) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).add_const (edge x)
  have b := ((a.const_mul 2).neg.cexp).mul (outgoing_abel m hm x hx)
  rw [show -(2*edge x) = ix x by unfold edge ix; ring] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h : 0 < (2*((ε:ℂ)+edge x)).re := by simpa [edge] using (mem_Ioi.mp hε)
  rw [radial_eq_kernel m h, mul_div_cancel_left₀ _ two_ne_zero]
  ring

end Cosmology.Inflation.Massive.Schlafli
