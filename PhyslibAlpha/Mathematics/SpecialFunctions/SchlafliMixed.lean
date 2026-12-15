/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.SpecialFunctions.Schlafli

/-!
# A mixed Schläfli moment and its continuation

Compute the Mellin transform with the linear factor 1 + zx.

## i. Overview

The Gamma recurrence combines the adjacent moments into one moment shifted
by two. This shift gives a convergent representation for Re s > −2 after
division by s² + m². The only excluded points in this half-plane are ±im.
Taking a boundary value of the decay rate then requires only the principal
power z^(−s), with its cut on the nonpositive real axis.

## ii. Key results

- `mixedIntegral_eq` identifies the ordinary integral with the continuation.
- `differentiableAt_continuedMixed` verifies regularity in the enlarged domain.
- `tendsto_continuedMixed` takes the Abel limit on either imaginary ray.

## iii. Table of contents

- A. Adjacent moments
- B. Complex rays and boundary values

## iv. References

- Mathlib, `Complex.Gamma_add_one` and `Complex.differentiableAt_Gamma`.
-/

open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Complex.Schlafli

/-!
## A. Adjacent moments
-/

/-- Denominator in the continuation of the adjacent-moment sum. -/
def quadratic (s : ℂ) (m : ℝ) := s^2+(m:ℂ)^2

lemma quadratic_eq (s : ℂ) (m : ℝ) : quadratic s m = (s+order m)*(s-order m) := by
  unfold quadratic
  rw [← sq_sub_sq, order, mul_pow, I_sq]
  ring

lemma quadratic_ne_zero {s : ℂ} (hs : 0 < s.re) (m : ℝ) : quadratic s m ≠ 0 := by
  rw [quadratic_eq]
  apply mul_ne_zero <;> apply ne_of_apply_ne Complex.re <;> simp [order, hs.ne']

lemma moment_recurrence {s : ℂ} (hs : 0 < s.re) (m : ℝ) :
    (2*s+1)*moment (s+1) m = quadratic s m*moment s m := by
  have h1 : 0 < (s+1/2).re := by simp; linarith
  have h2 : s+1/2 ≠ 0 := ne_of_apply_ne Complex.re (by simpa using h1.ne')
  have hh := quadratic_eq s m
  have p := (mul_ne_zero_iff.mp (hh ▸ quadratic_ne_zero hs m))
  rw [mellin (by simp; linarith : 0 < (s+1).re) m, mellin hs m,
    show s+1+order m = s+order m+1 by ring, show s+1-order m=s-order m+1 by ring,
    show s+1+1/2=s+1/2+1 by ring, Gamma_add_one _ p.1, Gamma_add_one _ p.2,
    Gamma_add_one _ h2, cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), cpow_one, hh,
    show 2*s+1=2*(s+1/2) by ring]
  generalize (2:ℂ)^s = a
  generalize Gamma (s+1/2) = b
  generalize s+1/2 = c at h2 ⊢
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-- Continue the sum as a whole. The integral in the shifted moment
converges on the entire open half-plane Re s > -2. -/
def mixedMoment (s : ℂ) (m : ℝ) := (2*s+3)*moment (s+2) m / quadratic s m

lemma mixedMoment_eq_sum {s : ℂ} (hs : 0 < s.re) (m : ℝ) :
    mixedMoment s m = moment s m + moment (s+1) m := by
  have e := moment_recurrence (by simp; linarith : 0 < (s+1).re) m
  rw [show s+1+1=s+2 by ring, show 2*(s+1)+1=2*s+3 by ring] at e
  rw [mixedMoment, div_eq_iff (quadratic_ne_zero hs m), e]
  have k := moment_recurrence hs m
  unfold quadratic at *
  linear_combination k

/-- Gamma formula in the enlarged domain. The shift keeps both numerator
arguments in the right half-plane even at s = −3/2 + iω. -/
lemma mixedMoment_eq_gamma {s : ℂ} (hs : -2 < s.re) (m : ℝ) :
    mixedMoment s m = (2*s+3) * (↑(Real.sqrt Real.pi)*Gamma (s+2+order m)*
      Gamma (s+2-order m) / ((2:ℂ)^(s+2)*Gamma (s+2+1/2))) / quadratic s m := by
  rw [mixedMoment, mellin (by simp; linarith : 0 < (s+2).re)]

lemma differentiableAt_mixedMoment {s : ℂ} (hs : -2 < s.re) (m : ℝ) (hn : quadratic s m ≠ 0) :
    DifferentiableAt ℂ (fun z => mixedMoment z m) s := by
  have he : (fun z => mixedMoment z m) =ᶠ[𝓝 s]
      fun z => (2*z+3)*(↑(Real.sqrt Real.pi)*Gamma (z+2+order m)*Gamma (z+2-order m) /
        ((2:ℂ)^(z+2)*Gamma (z+2+1/2))) / quadratic z m := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hs)] with z hz
    change -2 < z.re at hz
    exact mixedMoment_eq_gamma hz m
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  have dg (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
    exact (hasDerivAt_Gamma_of_re_pos hz).differentiableAt
  have d (f : ℂ → ℂ) (df : DifferentiableAt ℂ f s) (hf : 0 < (f s).re) :=
    (dg _ hf).comp s df
  apply DifferentiableAt.fun_div
  · apply DifferentiableAt.fun_mul (by fun_prop)
    apply DifferentiableAt.fun_div
    · apply DifferentiableAt.fun_mul
      · apply DifferentiableAt.fun_mul (differentiableAt_const _)
        exact d (fun z => z+2+order m) (by fun_prop) (by simp [order]; linarith)
      · exact d (fun z => z+2-order m) (by fun_prop) (by simp [order]; linarith)
    · apply DifferentiableAt.fun_mul
      · fun_prop (disch := norm_num [mem_slitPlane_iff])
      · exact d (fun z => z+2+1/2) (by fun_prop) (by simp; linarith)
    · exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num)))
        (Gamma_ne_zero_of_re_pos (by simp; linarith))
  · unfold quadratic; fun_prop
  · exact hn

/-!
## B. Complex rays and boundary values
-/

/-- Integral with the linear polynomial evaluated on the same ray as the kernel. -/
def mixedIntegral (s : ℂ) (m : ℝ) (z : ℂ) :=
  ∫ x in Ioi (0:ℝ), (1+z*x)*integrand s m z x

lemma tilted {s z : ℂ} (hs : 0 < s.re) (m : ℝ) (hz : 0 < z.re) :
    (∫ x in Ioi (0:ℝ), integrand s m z x) = z^(-s)*moment s m := by
  have e : ∀ x : ℝ, (x:ℂ)^(s-1)*radial m x = integrand s m 1 x := by
    intro x
    rw [integrand_eq, one_mul]
  simp_rw [moment, e, integrand, integral_const_mul]
  have o : 0 < (1:ℂ).re := by simp
  rw [← integral_integral_swap (integrable_jointKernel hs m hz),
    ← integral_integral_swap (integrable_jointKernel hs m o),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [integral_jointKernel hs m hz ht, integral_jointKernel hs m o ht, one_cpow]
  ring

/-- Continue the moment in s, retaining the scale factor on the principal branch. -/
def continuedMixed (s : ℂ) (m : ℝ) (z : ℂ) := z^(-s)*mixedMoment s m

lemma integrableOn_integrand {s z : ℂ} (hs : 0 < s.re) (m : ℝ) (hz : 0 < z.re) :
    IntegrableOn (integrand s m z) (Ioi 0) :=
  (integrable_jointKernel hs m hz).integral_prod_right.const_mul (1/2:ℂ)

lemma integrand_add_one (s : ℂ) (m : ℝ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    integrand (s+1) m z x = x*integrand s m z x := by
  simp only [integrand, jointKernel, DampedMoment.kernel_add_one _ _ _ hx, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  ring

lemma integrableOn_mixed {s z : ℂ} (hs : 0 < s.re) (m : ℝ) (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => (1+z*x)*integrand s m z x) (Ioi 0) := by
  have hs' : 0 < (s+1).re := by simp; linarith
  apply ((integrableOn_integrand hs m hz).add
    ((integrableOn_integrand hs' m hz).const_mul z)).congr_fun _ measurableSet_Ioi
  intro x hx
  simp only [Pi.add_apply, integrand_add_one s m z hx]
  ring

lemma mixedIntegral_eq {s z : ℂ} (hs : 0 < s.re) (m : ℝ) (hz : 0 < z.re) :
    mixedIntegral s m z = continuedMixed s m z := by
  have hs' : 0 < (s+1).re := by simp; linarith
  have he : mixedIntegral s m z = ∫ x in Ioi (0:ℝ), integrand s m z x+z*integrand (s+1) m z x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [integrand_add_one s m z hx]
    ring
  have hn : z ≠ 0 := ne_of_apply_ne Complex.re hz.ne'
  rw [he, integral_add (integrableOn_integrand hs m hz)
    ((integrableOn_integrand hs' m hz).const_mul z), integral_const_mul, tilted hs m hz,
    tilted hs' m hz, continuedMixed, mixedMoment_eq_sum hs m, neg_add, cpow_add _ _ hn,
    cpow_neg z 1, cpow_one]
  field_simp

lemma differentiableAt_continuedMixed {s z : ℂ} (hs : -2 < s.re) (m : ℝ) (hz : 0 < z.re)
    (hd : quadratic s m ≠ 0) : DifferentiableAt ℂ (fun w => continuedMixed w m z) s := by
  have hn : z ≠ 0 := ne_of_apply_ne Complex.re hz.ne'
  apply DifferentiableAt.mul _ (differentiableAt_mixedMoment hs m hd)
  simp only [cpow_def_of_ne_zero hn]
  fun_prop

/-- Holomorphy holds throughout the half-plane punctured at the two possible poles. -/
lemma analyticAt_continuedMixed {s z : ℂ} (hs : -2 < s.re) (m : ℝ) (hz : 0 < z.re)
    (hd : quadratic s m ≠ 0) : AnalyticAt ℂ (fun w => continuedMixed w m z) s := by
  have ho : IsOpen {w : ℂ | -2 < w.re ∧ quadratic w m ≠ 0} :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_ne_fun (by unfold quadratic; fun_prop) continuous_const)
  refine DifferentiableOn.analyticOnNhd ?_ ho s ⟨hs, hd⟩
  exact fun _ hw => (differentiableAt_continuedMixed hw.1 m hz hw.2).differentiableWithinAt

/-- The Abel boundary values at nonzero imaginary rates use the same mixed moment. -/
lemma tendsto_continuedMixed (s : ℂ) (m : ℝ) {j : ℂ} (hj : j.im ≠ 0) :
    Tendsto (fun ε : ℝ => continuedMixed s m (ε+j)) (𝓝[>] 0) (𝓝 (continuedMixed s m j)) := by
  have h : ContinuousAt (continuedMixed s m) j :=
    (continuousAt_id.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inr hj))).mul
      continuousAt_const
  apply h.tendsto.comp
  simpa using! ((continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).add_const j

/-- Boundary value of the ordinary integral in the common convergence domain. -/
lemma tendsto_mixedIntegral {s : ℂ} (hs : 0 < s.re) (m : ℝ) {j : ℂ}
    (hr : j.re = 0) (hi : j.im ≠ 0) :
    Tendsto (fun ε : ℝ => mixedIntegral s m (ε+j)) (𝓝[>] 0) (𝓝 (continuedMixed s m j)) := by
  apply (tendsto_continuedMixed s m hi).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mixedIntegral_eq hs m (by simpa [hr] using (mem_Ioi.mp hε) : 0 < ((ε:ℂ)+j).re)).symm

end Complex.Schlafli
