/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Vacuum

/-!
# Quadratic error for nonzero imaginary order

## i. Overview

Separate the two Euler frequencies by their logarithmic derivatives.
After removing a unit phase, the derivative of each error is bounded
by a constant times the argument. Integrating gives a quadratic bound.

## ii. Key results

- `small_bound` controls the kernel near the origin.
- `large_bound` gives decay at large argument.
- `quadratic_error` bounds the two-frequency remainder.

## iii. Table of contents

- A. Kernel bounds
- B. Separation of the two frequencies

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. Kernel bounds
-/

lemma small_bound (m : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 → ‖continuation m z‖ ≤ C := by
  have r (y : ℝ) : ∃ c : ℝ, ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 →
      ‖z^(-ix y)*Gamma (ix y) + remainder y z‖ ≤ c := by
    have k := (isCompact_closedBall (0:ℂ) 1).inter_right
      (isClosed_le (continuous_const (y:=(0:ℝ))) continuous_re)
    obtain ⟨c,hc⟩ := k.exists_bound_of_continuousOn (f := remainder y)
      fun z _ => (cont_remainder y z).mono inter_subset_right
    refine ⟨Real.exp (Real.pi*|y|)*‖Gamma (ix y)‖ + c,?_⟩
    intro z hz n he
    apply (norm_add_le _ _).trans
    apply add_le_add _ (hc z ⟨by simpa using he,hz⟩)
    rw [norm_mul,cpow_def_of_ne_zero n,norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_le_exp]
    have t := mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨(neg_pi_lt_arg z).le,arg_le_pi z⟩) (abs_nonneg y)
    rw [← abs_mul] at t
    simpa [ix,log_im] using (le_abs_self (z.arg*y)).trans t
  obtain ⟨u,h⟩ := r m
  obtain ⟨v,j⟩ := r (-m)
  refine ⟨(u+v)/2,?_⟩
  intro z hz n he
  rw [continuation,add_add_add_comm,norm_div,norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (h z hz n he) (j z hz n he))) (by norm_num)

lemma large_bound (m : ℝ) (hm : m ≠ 0) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.re → 1/2 ≤ ‖z‖ →
      Real.sqrt (2*‖z‖) * ‖continuation m z‖ ≤ C := by
  refine ⟨2*Saddle.majorant m + Real.sqrt 2 * Real.sqrt Real.pi/2,?_⟩
  intro z hz he
  rw [← kernel_eq m hm hz]
  have hp : 0 < ‖z‖ := by linarith
  have t := Saddle.comparison m hz
  rw [norm_mul] at t
  have e : ‖exp (-z*2)‖ ≤ 1 := by
    rw [norm_exp,Real.exp_le_one_iff]
    norm_num [mul_re]
    linarith
  have g : ‖Saddle.g z‖ ≤ Real.sqrt Real.pi / Real.sqrt ‖z‖ / 2 := by
    rw [Saddle.g,norm_mul,norm_div,
      show (1/2:ℂ) = ↑(1/2:ℝ) by push_cast;rfl,
      norm_cpow_real,← Real.sqrt_eq_rpow,norm_div,norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Real.sqrt_div Real.pi_pos.le,norm_ofNat]
    exact mul_le_of_le_one_left (by positivity) e
  apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (Saddle.g z))
    (Real.sqrt_nonneg (2*‖z‖))).trans
  rw [mul_add]
  apply add_le_add
  · have l : Real.sqrt (2*‖z‖) ≤ 2*‖z‖ := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (by linarith)
  · apply (mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_mul (by norm_num)]
    have r := (Real.sqrt_pos.mpr hp).ne'
    exact le_of_eq (by field_simp)

/-!
## B. Separation of the two frequencies
-/

private def error (m x : ℝ) :=
  edge x * speed m (edge x) - ix m * continuation m (edge x) +
    ix m * ((edge x)^(-ix m)*Gamma (ix m))

private lemma error_zero (m : ℝ) (hm : m ≠ 0) :
    Tendsto (error m) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto edge (𝓝[>] 0) (𝓝[rightSide] 0) := by
    have e : Continuous edge := by unfold edge;fun_prop
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun x => by simp [rightSide,edge]⟩
    simpa [edge] using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e := tendsto_nhdsWithin_iff.mp h |>.1
  have j := ((((e.neg.cexp).sub (e.neg.mul_const 2).cexp).sub
    (((cont_remainder m 0).tendsto.comp h).const_mul (ix m))).sub
      (e.mul (((low_cont m 0).tendsto.comp h).add ((low_cont (-m) 0).tendsto.comp h))))
  simp only [remainder_zero,zero_mul,mul_zero,neg_zero,sub_self] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n := slitPlane_ne_zero (edge_slit hx)
  have a := ix_ne m hm
  simp only [error,speed,hVel,hExt,continuation,Function.comp_apply,
    show ix (-m) = -ix m by simp [ix]]
  field_simp
  ring

private lemma deriv_error (m : ℝ) (hm : m ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^ix m * error m t)
      (-(x:ℂ)^ix m * x * continuation m (edge x)) x := by
  have n := slitPlane_ne_zero (edge_slit hx)
  have a := ofReal_ne_zero.mpr hx.ne'
  obtain ⟨d,b⟩ := edge_equation m hm hx
  have ed : HasDerivAt edge beta x := by
    apply (((dreal x).div_const 2).const_mul (-I)).congr_deriv
    unfold beta;ring
  have cp := ((hasDerivAt_id' (edge x)).cpow_const (c := -ix m) (edge_slit hx)).comp x ed
  apply ((hasDerivAt_ofReal_cpow_const hx.ne' (ix_ne m hm)).mul
    (((ed.mul b).sub (d.const_mul (ix m))).add
      ((cp.mul_const (Gamma (ix m))).const_mul (ix m)))).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,cpow_sub _ _ n,
    cpow_sub _ _ a,cpow_one,mul_one,acceleration]
  generalize continuation m (edge x) = U
  generalize speed m (edge x) = P
  generalize edge x ^ (-ix m) = L
  unfold edge beta ix
  field_simp [I_ne_zero]
  ring_nf
  simp only [I_sq]
  ring

private lemma error_bound (m : ℝ) (hm : m ≠ 0) :
    error m =O[𝓝[>] 0] fun x : ℝ => x^2 := by
  obtain ⟨C,hC⟩ := small_bound m
  let f (t : ℝ) := (t:ℂ)^ix m * error m t
  have unit (t : ℝ) (ht : 0 < t) : ‖(t:ℂ)^ix m‖ = 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos ht];simp [ix]
  have e : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp (error_zero m hm)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [f,unit t ht]
  apply IsBigO.of_bound |C|
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx h1
  have hp := mem_Ioi.mp hx
  have b (t : ℝ) (ht : t ∈ Ioc 0 x) : ‖deriv f t‖ ≤ x*|C| := by
    have w := hC (edge t) (by simp [edge]) (slitPlane_ne_zero (edge_slit ht.1))
      (by simp [edge,abs_of_pos ht.1];linarith [ht.2,show x < 1 from h1])
    rw [(show HasDerivAt f _ t from deriv_error m hm ht.1).deriv,norm_mul,norm_mul,norm_neg,
      unit t ht.1,norm_real,Real.norm_eq_abs,abs_of_pos ht.1,one_mul]
    exact mul_le_mul ht.2 (w.trans (le_abs_self C)) (norm_nonneg _) hp.le
  have d := ((tendsto_const_nhds (x := f x)).sub e).norm
  rw [sub_zero] at d
  have v : ‖f x‖ ≤ x*|C| *x := by
    apply le_of_tendsto d
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hp)] with t ht he
    have p := (convex_Ioc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
      (fun _ (hs : _ ∈ Ioc (0:ℝ) x) => (deriv_error m hm hs.1).differentiableAt) b
      ⟨ht,(show t < x from he).le⟩ ⟨hp,le_rfl⟩
    apply p.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr he)]
    exact sub_le_self _ (mem_Ioi.mp ht).le
  simpa [f,unit x hp,Real.norm_eq_abs,abs_of_pos hp,sq,mul_assoc,mul_comm,mul_left_comm] using v

/-- Sum of the two leading oscillatory powers with their complex coefficients. -/
def leading (m x : ℝ) :=
  late m*(x:ℂ)^ix m + late (-m)*(x:ℂ)^ix (-m)

/-- Quantitative remainder for the two-frequency expansion. -/
lemma quadratic_error {m : ℝ} (hm : m ≠ 0) :
    (fun x : ℝ => outgoing m x - leading m x) =O[𝓝[>] 0] fun x : ℝ => x^2 := by
  have j := ((error_bound (-m) (neg_ne_zero.mpr hm)).sub
    (error_bound m hm)).const_mul_left (factor/(2*ix m))
  apply j.congr'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have b := ix_ne m hm
    rw [leading,← branch m x hx,← branch (-m) x hx,neg_neg,outgoing]
    simp only [error,speed,continuation,neg_neg,show ix (-m) = -ix m by simp [ix]]
    field_simp
    ring
  · exact .rfl

end Cosmology.Inflation.Massive.Schlafli
