/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.ContactMoment
public import PhyslibAlpha.Mathematics.Analysis.SoftLimit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Soft shifts in regulated contact integrals

## i. Overview

Expand a contact amplitude in a soft change of its total energy. Taking
absolute values of the time integrand first loses powers of the damping
parameter. After integration, a lower bound on the energy along the segment
controls the error uniformly in the damping. The exponent can be complex.

## ii. Key results

- `contact_shift_bound` compares two regulated vertices at different energies.
- `integrated_contact_shift` transports this estimate through a further integral.
- `contact_joint_limit` permits a moving energy and a moving Abel regulator.

## iii. Table of contents

- A. A uniform bound off zero energy
- B. Weighted vertices and joint limits

## iv. References

- The time convention and definition of a contact kernel are those of
  `PhyslibAlpha.QFT.InIn.ContactMoment`.
-/

open Complex Filter MeasureTheory Set DampedMoment
open scoped Topology
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. A uniform bound off zero energy
-/

/-- A Lipschitz constant for the time integral at energies at least P.
The exponential bounds the phase of the principal complex power. -/
def shiftConstant (s : ℂ) (P : ℝ) : ℝ :=
  P ^ (-(s.re + 2)) * Real.exp (Real.pi * |s.im|) * ‖Gamma (s + 1 + 1)‖

private lemma moment_bound {a z : ℂ} {P : ℝ} (ha : 0 < a.re) (hp : 0 < P)
    (hz : 0 < z.re) (hg : P ≤ ‖z‖) :
    ‖ray (kernel a z)‖ ≤ P ^ (-a.re) * Real.exp (Real.pi * |a.im|) * ‖Gamma a‖ := by
  rw [laplace ha hz, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_cpow_le _ _).trans
  rw [div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · rw [neg_re]
    exact Real.rpow_le_rpow_of_nonpos hp hg (by linarith)
  · rw [Real.exp_le_exp, neg_im, mul_neg, neg_neg]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_arg_le_pi _)

private lemma derivative_bound {s z : ℂ} {P : ℝ} (hs : -1 < s.re) (hp : 0 < P)
    (hz : 0 < z.re) (hg : P ≤ ‖z‖) :
    ‖-ray (kernel (s + 1 + 1) z)‖ ≤ shiftConstant s P := by
  have ha : 0 < (s + 1 + 1).re := by simp; linarith
  have he : (s + 1 + 1).re = s.re + 2 := by simp; ring
  simpa only [norm_neg, he, add_im, one_im, add_zero, shiftConstant] using moment_bound ha hp hz hg

private lemma contact_ray (C : ℂ) {s : ℂ} (hs : -1 < s.re) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    (∫ t in Ioi 0, contactKernel C s K ε t) =
      C * ray (kernel (s + 1) (ε - I * K)) := by
  rw [(integral_contactKernel C hs K he).2,
    laplace (by simpa using neg_lt_iff_pos_add.mp hs) (by simpa using he)]

/-- P is a common lower energy bound. The two energies can occur in either order. -/
lemma contact_shift_bound (C : ℂ) {s : ℂ} {P K L ε : ℝ}
    (hs : -1 < s.re) (hp : 0 < P) (hk : P ≤ K) (hl : P ≤ L) (he : 0 < ε) :
    ‖(∫ t in Ioi 0, contactKernel C s L ε t) - ∫ t in Ioi 0, contactKernel C s K ε t‖ ≤
      ‖C‖ * (shiftConstant s P * |L - K|) := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im ≤ -P}
  have hu : Convex ℝ U := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_le (-P))
  have h (w : ℝ) (hw : P ≤ w) : (ε : ℂ) - I * w ∈ U := by simp [U, he, hw]
  have ha : 0 < (s + 1).re := by simpa using neg_lt_iff_pos_add.mp hs
  have b := hu.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z (hz : z ∈ U) => (hasDerivAt_ray ha hz.1).hasDerivWithinAt)
    (fun z (hz : z ∈ U) => derivative_bound hs hp hz.1
      ((show P ≤ -z.im by linarith [show z.im ≤ -P from hz.2]).trans
        ((neg_le_abs _).trans (abs_im_le_norm _)))) (h K hk) (h L hl)
  have d : (ε : ℂ) - I * L - (ε - I * K) = -I * ↑(L - K) := by push_cast; ring
  rw [d, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs] at b
  rw [contact_ray C hs L he, contact_ray C hs K he, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

/-!
## B. Weighted vertices and joint limits
-/

/-- The outer variable can include time or momentum. An integrable amplitude
and a uniform energy shift control the error, even on an unbounded domain. -/
lemma integrated_contact_shift {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℂ} {P ε δ : ℝ} (hs : -1 < s.re) (hp : 0 < P) (he : 0 < ε)
    (C : X → ℂ) (K L : X → ℝ) (hi : Integrable C μ)
    (hK : AEStronglyMeasurable K μ) (hL : AEStronglyMeasurable L μ)
    (h : ∀ᵐ x ∂μ, P ≤ K x ∧ P ≤ L x ∧ |L x - K x| ≤ δ) :
    ‖(∫ x, (∫ t in Ioi 0, contactKernel (C x) s (L x) ε t) ∂μ) -
      ∫ x, (∫ t in Ioi 0, contactKernel (C x) s (K x) ε t) ∂μ‖ ≤
      shiftConstant s P * δ * ∫ x, ‖C x‖ ∂μ := by
  have m (E : X → ℝ) (hm : AEStronglyMeasurable E μ) :
      AEStronglyMeasurable (fun x => ∫ t in Ioi 0, contactKernel (C x) s (E x) ε t) μ := by
    simp_rw [(integral_contactKernel _ hs _ he).2]
    apply hi.aestronglyMeasurable.mul
    have hc : Continuous (fun y : ℝ => ((ε : ℂ) - I*y)^(-(s+1))*Gamma (s+1)) :=
      (Continuous.cpow (by fun_prop) continuous_const fun y =>
        mem_slitPlane_iff.mpr (.inl (by simpa using he))).mul continuous_const
    exact hc.comp_aestronglyMeasurable hm
  have hiK : Integrable (fun x => ∫ t in Ioi 0, contactKernel (C x) s (K x) ε t) μ := by
    have ha : 0 < (s + 1).re := by simpa using neg_lt_iff_pos_add.mp hs
    have hb := hi.norm.mul_const
      (P ^ (-(s + 1).re) * Real.exp (Real.pi * |(s + 1).im|) * ‖Gamma (s+1)‖)
    apply hb.mono' (m K hK)
    filter_upwards [h] with x hx
    rw [contact_ray _ hs _ he, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply moment_bound ha hp (by simpa using he)
    apply le_trans _ (abs_im_le_norm _)
    simpa [abs_of_pos (hp.trans_le hx.1)] using hx.1
  refine (SoftLimit.error hiK hi.norm (m L hL) ?_).2
  filter_upwards [h] with x hx
  apply (contact_shift_bound (C x) hs hp hx.1 hx.2.1 he).trans
  rw [mul_comm (shiftConstant s P * δ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx.2.2 (by unfold shiftConstant; positivity)) (norm_nonneg _)

/-- Simultaneous removal of the Abel regulator and a soft energy shift.
No rate comparison is needed at nonzero limiting energy. -/
lemma contact_joint_limit {X : Type*} {l : Filter X} {K ε : X → ℝ} {P : ℝ}
    (C : ℂ) {s : ℂ} (hs : -1 < s.re) (hp : P ≠ 0)
    (hk : Tendsto K l (𝓝 P)) (he : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun x => ∫ t in Ioi 0, contactKernel C s (K x) (ε x) t) l
      (𝓝 (C * ((-(I * P))^(-(s + 1)) * Gamma (s + 1)))) := by
  have h : Tendsto (fun x => (ε x : ℂ) - I * K x) l (𝓝 (-(I * P))) := by
    simpa using (tendsto_nhdsWithin_iff.mp he).1.ofReal.sub (hk.ofReal.const_mul I)
  have hz : -(I * P) ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hp))
  refine (((h.cpow tendsto_const_nhds hz).mul_const _).const_mul C).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2] with x hx
  exact (integral_contactKernel C hs (K x) hx).2.symm

end QFT.InIn
