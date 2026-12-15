/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.DampedMoment

/-!
# Schläfli integral of imaginary order

Compute the Mellin transform of the exponentially weighted modified Bessel kernel.

## i. Overview

Use the Schläfli integral as the definition of exp(−x) Kᵢₘ(x) on the right half-plane.
The coordinate t = exp(u)/(1 + exp(u)) sends the two ends of the real u-axis
to 0 and 1. Then 1 + cosh u = 1/(2t(1−t)). All complex powers use the principal
logarithm. The scale is positive so multiplication by it preserves the argument
of a decay rate z with Re z > 0.

## ii. Key results

- `integrable_jointKernel` gives absolute integrability for Re s, Re z > 0.
- `mellin` evaluates the Mellin transform by the beta integral and duplication.

## iii. Table of contents

- A. Compactified kernel and absolute convergence
- B. Mellin transform

## iv. References

- [DLMF 10.32.9](https://dlmf.nist.gov/10.32.E9), extended evenly in u.
- Gradshteyn and Ryzhik, 6.621.3, equal exponential and Bessel scales.
-/

open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Complex.Schlafli

/-!
## A. Compactified kernel and absolute convergence
-/

/-- Imaginary order of the Schläfli integral. -/
def order (m : ℝ) : ℂ := m * I

/-- Reciprocal decay rate in the compactified variable. -/
def scale (t : ℝ) := 2*t*(1-t)

/-- Oscillatory weight including the Jacobian of the compactification. -/
def weight (m t : ℝ) := (t:ℂ)^(order m-1)*(1-(t:ℂ))^(-order m-1)

/-- The weighted kernel exp(−x) Kᵢₘ(x) for Re x > 0. -/
def radial (m : ℝ) (x : ℂ) :=
  (1/2:ℂ)*∫ t in Ioo (0:ℝ) 1, weight m t * Complex.exp (-(↑((scale t)⁻¹)*x))

/-- Mellin transform on the positive real ray. -/
def moment (s : ℂ) (m : ℝ) :=
  ∫ x in Ioi (0:ℝ), (x:ℂ)^(s-1)*radial m x

/-- Joint density on (0, 1) × (0, ∞), with complex decay rate z. -/
def jointKernel (s : ℂ) (m : ℝ) (z : ℂ) (t x : ℝ) :=
  weight m t * DampedMoment.kernel s (↑((scale t)⁻¹)*z) x

lemma scale_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < scale t :=
  mul_pos (mul_pos two_pos ht.1) (sub_pos.mpr ht.2)

/-- For a fixed argument the exponential controls both ends of the t interval.
The estimate uses u exp(−u) ≤ 1 at u = Re x / scale t. -/
lemma integrableOn_radial (m : ℝ) {x : ℂ} (hx : 0 < x.re) :
    IntegrableOn (fun t => weight m t * exp (-(↑((scale t)⁻¹)*x))) (Ioo 0 1) := by
  apply Integrable.mono' (integrableOn_const (C := 2 / x.re) (by simp))
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    intro t ht
    have h := scale_pos ht
    have h₁ : (t:ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (.inl ht.1)
    have h₂ : 1-(t:ℂ) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (.inl (by simpa using sub_pos.mpr ht.2))
    have c : Continuous scale := by unfold scale; fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold weight
    apply ContinuousAt.mul
    · exact (continuous_ofReal.continuousAt.cpow continuousAt_const h₁).mul
        ((continuousAt_const.sub continuous_ofReal.continuousAt).cpow continuousAt_const h₂)
    · fun_prop (disch := first | exact h.ne' | exact ofReal_ne_zero.mpr h.ne')
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h := scale_pos ht
  have hw : ‖weight m t‖ = 2*(scale t)⁻¹ := by
    rw [weight, norm_mul, ← show ↑(1-t:ℝ) = 1-(t:ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
    simp [order, scale, Real.rpow_neg_one]
    ring
  rw [norm_mul, hw, norm_exp, neg_re, re_ofReal_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hx]
  linarith [Real.add_one_le_exp ((scale t)⁻¹*x.re)]

lemma tilt_pos {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < (↑((scale t)⁻¹)*z).re := by simpa using mul_pos (inv_pos.mpr (scale_pos ht)) hz

lemma integral_jointKernel {s : ℂ} (hs : 0 < s.re) (m : ℝ) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in Ioi (0:ℝ), jointKernel s m z t x) =
      z^(-s) * ((2:ℂ)^s * Gamma s)*((t:ℂ)^(s+order m-1)*(1-(t:ℂ))^(s-order m-1)) := by
  have h := scale_pos ht
  unfold jointKernel DampedMoment.kernel
  have he := DampedMoment.laplace hs (tilt_pos hz ht)
  unfold DampedMoment.ray DampedMoment.kernel at he
  have ar : (↑((scale t)⁻¹):ℂ).arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_ofReal_of_nonneg (inv_pos.mpr h).le, zero_add]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  rw [integral_const_mul, he, mul_cpow ar, ofReal_inv, inv_cpow_eq_ite,
    ite_eq_right (by rw [arg_ofReal_of_nonneg h.le]; exact Real.pi_pos.ne), cpow_neg, inv_inv]
  have ht' := sub_pos.mpr ht.2
  unfold scale weight
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_pos two_pos ht.1).le ht'.le,
    ofReal_mul, mul_cpow_ofReal_nonneg zero_le_two ht.1.le, ofReal_ofNat, ofReal_sub, ofReal_one,
    show s+order m-1=s+(order m-1) by ring, show s-order m-1=s+(-order m-1) by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
    cpow_add _ _ (show 1-(t:ℂ) ≠ 0 by exact_mod_cast ht'.ne')]
  ring

lemma integral_norm_jointKernel {s : ℂ} (hs : 0 < s.re) (m : ℝ) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in Ioi (0:ℝ), ‖jointKernel s m z t x‖) =
      ‖(z.re:ℂ)^(-(s.re:ℂ)) * ((2:ℂ)^(s.re:ℂ) * Gamma (s.re:ℂ))*
        ((t:ℂ)^((s.re:ℂ)-1)*(1-(t:ℂ))^((s.re:ℂ)-1))‖ := by
  have h : (∫ x in Ioi (0:ℝ), jointKernel (s.re:ℂ) 0 (z.re:ℂ) t x) =
      ↑(∫ x in Ioi (0:ℝ), ‖jointKernel s m z t x‖) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' := mem_Ioi.mp hx
    have ht' := sub_pos.mpr ht.2
    simp only [jointKernel, weight, DampedMoment.kernel, norm_mul, norm_exp,
      ← show ↑(1-t:ℝ) = 1-(t:ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos ht',
      norm_cpow_eq_rpow_re_of_pos hx', ofReal_mul, ofReal_cpow ht.1.le, ofReal_cpow ht'.le,
      ofReal_cpow hx'.le, ofReal_exp]
    simp [order]
  rw [integral_jointKernel (s := (s.re:ℂ)) hs 0 (show 0 < (z.re:ℂ).re from hz) ht] at h
  simp only [order, ofReal_zero, zero_mul, add_zero, sub_zero] at h
  rw [h, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma integrable_jointKernel {s : ℂ} (hs : 0 < s.re) (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (jointKernel s m z))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
  have meas : AEStronglyMeasurable (Function.uncurry (jointKernel s m z))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioo.prod measurableSet_Ioi)
    intro p hp
    have h₁ : 0 < p.1 := hp.1.1
    have h₂ : 0 < 1-p.1 := sub_pos.mpr hp.1.2
    have h₃ : 0 < p.2 := hp.2
    have h₄ := scale_pos hp.1
    apply ContinuousAt.continuousWithinAt
    unfold Function.uncurry jointKernel weight DampedMoment.kernel
    apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact (continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const
          (mem_slitPlane_iff.mpr (.inl h₁))
      · exact (continuousAt_const.sub (continuous_ofReal.comp continuous_fst).continuousAt).cpow
          continuousAt_const (mem_slitPlane_iff.mpr (.inl (by simpa using h₂)))
    · apply ContinuousAt.mul
      · exact (continuous_ofReal.comp continuous_snd).continuousAt.cpow continuousAt_const
          (mem_slitPlane_iff.mpr (.inl h₃))
      · have c : Continuous scale := by unfold scale; fun_prop
        fun_prop (disch := first | exact ofReal_ne_zero.mpr h₄.ne' | exact h₄.ne')
  apply (integrable_prod_iff meas).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (DampedMoment.integrableOn_kernel hs (tilt_pos hz ht)).const_mul (weight m t)
  · have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (betaIntegral_convergent (u := (s.re:ℂ)) (v := (s.re:ℂ)) hs hs)
    apply (((h.mono_set Ioo_subset_Ioc_self).const_mul
      ((z.re:ℂ)^(-(s.re:ℂ)) * ((2:ℂ)^(s.re:ℂ)*Gamma (s.re:ℂ)))).norm).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      using (integral_norm_jointKernel hs m hz ht).symm

/-!
## B. Mellin transform
-/

/-- Mellin density on the ray with complex scale z. -/
def integrand (s : ℂ) (m : ℝ) (z : ℂ) (x : ℝ) :=
  (1/2:ℂ)* ∫ t in Ioo (0:ℝ) 1, jointKernel s m z t x

lemma integrand_eq (s : ℂ) (m : ℝ) (z : ℂ) (x : ℝ) :
    integrand s m z x = (x:ℂ)^(s-1) * radial m (z*x) := by
  simp only [radial, integrand, jointKernel, DampedMoment.kernel, ← integral_const_mul, mul_assoc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  ring

/-- The Gamma product for the exponentially weighted Mellin integral. -/
lemma mellin {s : ℂ} (hs : 0 < s.re) (m : ℝ) :
    moment s m = ↑(Real.sqrt Real.pi) * Gamma (s+order m)*Gamma (s-order m) /
      ((2:ℂ)^s * Gamma (s+1/2)) := by
  have h : moment s m = (1/2:ℂ) * ∫ t in Ioo (0:ℝ) 1, ∫ x in Ioi (0:ℝ), jointKernel s m 1 t x := by
    rw [integral_integral_swap (integrable_jointKernel hs m (show 0 < (1:ℂ).re by simp)),
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [radial, jointKernel, mul_one, DampedMoment.kernel, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    ring
  have e : (∫ t in Ioo (0:ℝ) 1, ∫ x in Ioi (0:ℝ), jointKernel s m 1 t x) =
      ((2:ℂ)^s*Gamma s)*betaIntegral (s+order m) (s-order m) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => by
      simpa using integral_jointKernel hs m (show 0 < (1:ℂ).re by simp) ht)
  have hn : 0 < (2*s).re := by simp; linarith
  have hd : 0 < (s+1/2).re := by simp; linarith
  have h2 : (2:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [h, e, betaIntegral_eq_Gamma_mul_div _ _ (by simpa [order]) (by simpa [order]),
    show s+order m+(s-order m) = 2*s by ring]
  have dup := Gamma_mul_Gamma_add_half s
  rw [cpow_sub _ _ (by norm_num : (2:ℂ) ≠ 0), cpow_one, two_mul,
    cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),
    ← two_mul s] at dup
  apply (eq_div_iff (mul_ne_zero h2 (Gamma_ne_zero_of_re_pos hd))).mpr
  have dd : Gamma s * Gamma (s+1/2)*((2:ℂ)^s*2^s) = Gamma (2*s)*↑(Real.sqrt Real.pi)*2 := by
    rw [dup]
    generalize (2:ℂ)^s = p at h2 ⊢
    field_simp
  generalize (2:ℂ)^s = p at dd ⊢
  generalize Gamma (s+1/2) = D at dd ⊢
  have hne := Gamma_ne_zero_of_re_pos hn
  generalize Gamma (2*s) = G at dd hne ⊢
  field_simp
  linear_combination Gamma (s+order m)*Gamma (s-order m)*dd

end Complex.Schlafli
