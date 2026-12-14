/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Laplace moments

Evaluate a regulated power on a positive ray.

## i. Overview

The positive real formula extends to the right half-plane by differentiating
under the integral and applying analytic uniqueness. The same integral occurs
for polynomial vertices and for nonintegral scaling dimensions.

## ii. Key results

- `hasDerivAt_ray` relates neighboring moments.
- `laplace` evaluates the moment for positive real parts.
- `moment` specializes to a natural power and proves integrability.

## iii. Table of contents

- A. Integrability on the positive ray
- B. Evaluation in the right half-plane

## iv. References

- Mathlib, `Complex.integral_cpow_mul_exp_neg_mul_Ioi` for real decay parameters.
-/

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace DampedMoment

/-!
## A. Integrability on the positive ray
-/

/-- A complex power with an exponential regulator on the positive real ray. -/
def kernel (a z : ℂ) (x : ℝ) := (x:ℂ)^(a-1)*Complex.exp (-(z*x))

/-- Integrate a complex scalar on the positive ray. -/
def ray (f : ℝ → ℂ) := ∫ x in Ioi (0:ℝ), f x

lemma continuousOn_kernel (a z : ℂ) : ContinuousOn (kernel a z) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul _ (by fun_prop)
  exact continuous_ofReal.continuousAt.cpow continuousAt_const
    (mem_slitPlane_iff.mpr (.inl hx))

lemma integrableOn_kernel {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (kernel a z) (Ioi 0) := by
  have hi : IntegrableOn (fun x => x^(a.re-1)*Real.exp (-z.re*x)) (Ioi (0:ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := a.re-1) (p := 1) (by linarith) one_pos hz
  apply hi.mono' ((continuousOn_kernel _ _).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp [kernel,norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),Complex.norm_exp]

lemma kernel_add_one (a z : ℂ) (x : ℝ) (hx : 0 < x) :
    kernel (a+1) z x = kernel a z x * x := by
  unfold kernel
  rw [show a+1-1 = a-1+1 by ring,cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),cpow_one]
  ring

/-!
## B. Evaluation in the right half-plane
-/

/-- Differentiation with respect to the decay rate raises the power by one. -/
lemma hasDerivAt_ray {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    HasDerivAt (fun v => ray (kernel a v)) (-ray (kernel (a + 1) w)) w := by
  have ha' : 0 < (a+1).re := by simp; linarith
  let D := fun v => fun x => - kernel (a+1) v x
  have hv : {v : ℂ | w.re/2 < v.re} ∈ 𝓝 w :=
    continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hw))
  have meas : ∀ᶠ v in 𝓝 w, AEStronglyMeasurable (kernel a v) (volume.restrict (Ioi 0)) :=
    .of_forall fun _ => (continuousOn_kernel _ _).aestronglyMeasurable measurableSet_Ioi
  have hb : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ v ∈ {v : ℂ | w.re/2 < v.re},
      ‖D v x‖ ≤ ‖kernel (a+1) (↑(w.re/2):ℂ) x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro v hv'
    simp only [D, norm_neg, kernel, norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ofReal_div,
      ofReal_ofNat, div_ofNat_re, div_ofNat_im, zero_div, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (le_of_lt hv') (mem_Ioi.mp hx).le
  have hd : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ v ∈ {v : ℂ | w.re/2 < v.re},
      HasDerivAt (fun t => kernel a t x) (D v x) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro v _
    apply ((((hasDerivAt_id' v).mul_const (x:ℂ)).neg.cexp).const_mul
      ((x:ℂ)^(a-1))).congr_deriv
    unfold D
    rw [kernel_add_one _ _ _ hx]
    simp only [Pi.neg_apply, kernel]
    ring
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hv meas (integrableOn_kernel ha hw)
    ((integrableOn_kernel ha' hw).neg.aestronglyMeasurable) hb
    (integrableOn_kernel ha' (by simpa using half_pos hw : 0 < (↑(w.re/2):ℂ).re)).norm hd).2
  simpa only [D, ray, integral_neg] using e

/-- Both the Mellin exponent and the decay parameter may be complex. -/
lemma laplace {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ray (kernel a z) = z^(-a)*Gamma a := by
  let U := {w : ℂ | 0 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h : DifferentiableOn ℂ (fun w => ray (kernel a w)) U :=
    fun _ hw => (hasDerivAt_ray ha hw).differentiableAt.differentiableWithinAt
  have g : DifferentiableOn ℂ (fun v => v^(-a)*Gamma a) U := by
    intro v hv
    exact ((differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (.inl hv))).mul_const
      (Gamma a)).differentiableWithinAt
  apply (h.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (g.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (show (1:ℂ) ∈ U by simp [U]) _ hz
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h₁ := (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    refine ⟨by simpa using h₁, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (mem_Ioi.mp hx).ne'
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := one_pos.trans hr
  unfold ray kernel
  rw [integral_cpow_mul_exp_neg_mul_Ioi ha hp,one_div,inv_cpow,cpow_neg]
  simp [arg_ofReal_of_nonneg hp.le,Real.pi_ne_zero.symm]

/-- Natural moments including the endpoint and tail integrability proof. -/
lemma moment (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^n * exp (-z * t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ)^n * exp (-z * t)) = n.factorial / z^(n+1) := by
  have ha : 0 < ((n : ℂ)+1).re := by simp; positivity
  have hi := integrableOn_kernel ha hz
  have h := laplace ha hz
  have e : kernel (n+1) z = fun t : ℝ => (t : ℂ)^n * exp (-z * t) := by
    funext t
    simp [kernel]
  rw [e] at hi
  rw [ray, e, cpow_neg, Gamma_nat_eq_factorial, ← Nat.cast_succ, cpow_natCast] at h
  exact ⟨hi, h.trans (by rw [div_eq_mul_inv, mul_comm])⟩

end DampedMoment
