/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.AbelAverage
public import PhyslibAlpha.Mathematics.Analysis.FinitePart
public import PhyslibAlpha.QFT.InIn.ContactMoment
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Endpoint averaging and subtraction for contact diagrams

## i. Overview

Set t = −τ. The past endpoint has a gamma distribution of shape two.
Its survival function multiplies the vertex by (1 + εt) exp(−εt).
At the late endpoint each branch receives its own local correction with
the same orientation and conjugation as its time integral.

## ii. Key results

- `hasRegulatedContact_average` gives the Abel value for a power of time.
- `branchCutoff_tendsto` removes both endpoints after local subtraction.
- `logKernel_abel` computes the logarithmic vertex at positive energy.

## iii. Table of contents

- A. Averaging a power of time
- B. Branches and finite parts
- C. Logarithmic endpoint
- D. Energy dependence and the Abel limit

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
- Creminelli, [Conformal invariance of scalar perturbations in inflation][c],
  Eqs. (8)–(9). [ref: creminelli2012]

[c]: https://arxiv.org/pdf/1108.0874v2#page=2
-/

open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Averaging a power of time
-/

/-- The regulator multiplies the full product of legs once. -/
def averagedKernel (C s : ℂ) (K ε t : ℝ) :=
  AbelAverage.damping ε t * contactKernel C s K 0 t

lemma averagedKernel_eq (C s : ℂ) (K ε : ℝ) {t : ℝ} (ht : 0 < t) :
    averagedKernel C s K ε t =
      contactKernel C s K ε t + ε * contactKernel C (s + 1) K ε t := by
  simp only [averagedKernel, AbelAverage.damping, contactKernel,
    cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_one, ofReal_zero, neg_zero,
    zero_mul, exp_zero]
  ring

/-- A finite average of the undamped contact integral is exactly the
integral of the regulated vertex, including the upper boundary mass. -/
lemma average_contactKernel (C s : ℂ) (K ε : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbelAverage.average ε a b (fun t => ∫ x in a..t, contactKernel C s K 0 x) =
      ∫ t in a..b, averagedKernel C s K ε t := by
  apply AbelAverage.average_integral
  intro t ht
  have hp : 0 < t := (lt_min ha hb).trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_const.mul
  exact ((continuous_ofReal.continuousAt.cpow continuousAt_const
    (mem_slitPlane_iff.mpr (.inl hp))).mul (by fun_prop)).mul (by fun_prop)

/-- The extra moment has a finite Abel value at nonzero energy. Its coefficient
ε therefore removes it from the observable. -/
lemma hasRegulatedContact_average (g : ℝ) (C : ℂ) {s : ℂ} (hs : -1 < s.re)
    {K : ℝ} (hK : K ≠ 0) :
    HasRegulatedContact (volume.restrict (Ioi 0)) g (averagedKernel C s K) (𝓝[>] 0)
      (ofReal (-2 * g * (C * ((-(I * K))^(-(s + 1)) * Gamma (s + 1))).im)) := by
  have hs' : -1 < (s + 1).re := by simp; linarith
  have heq (ε : ℝ) : averagedKernel C s K ε =ᵐ[volume.restrict (Ioi 0)]
      fun t => contactKernel C s K ε t + ε * contactKernel C (s + 1) K ε t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => averagedKernel_eq _ _ _ _ ht
  constructor
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have hi := (integral_contactKernel C hs K he).1.add
      ((integral_contactKernel C hs' K he).1.const_mul (ε : ℂ))
    exact (HasSeparateContact.of_integrable g (hi.congr (heq ε).symm)).integrable
  have hz := (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := (integral_contactKernel_tendsto C hs hK).add
    (hz.mul (integral_contactKernel_tendsto C hs' hK))
  rw [ofReal_zero, zero_mul, add_zero] at h
  refine ((continuous_ofReal.tendsto _).comp
    (((continuous_im.tendsto _).comp h).const_mul (-2 * g))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [contactSum_eq, integral_congr_ae (heq ε), integral_add (integral_contactKernel C hs K he).1
    ((integral_contactKernel C hs' K he).1.const_mul (ε : ℂ)), integral_const_mul]
  rfl

/-!
## B. Branches and finite parts
-/

open FinitePart

/-- Apply the same two branch weights to the integral and its local correction. -/
def branchCutoff (g : ℝ) (f : ℝ → ℂ) (s : ℂ) (c : ℕ → ℂ) (N : ℕ) (a b : ℝ) :=
  contactSum (volume.restrict (Ioc a b)) g f + contactDensity g (correction s c N) a

variable {f : ℝ → ℂ} {s : ℂ} {c : ℕ → ℂ} {N : ℕ}

/-- The common real part cancels on the regulated interval. -/
lemma branchCutoff_eq (g : ℝ) (f : ℝ → ℂ) (s : ℂ) (c : ℕ → ℂ) (N : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    branchCutoff g f s c N a b = ofReal (-2 * g * (cutoff f s c N a b).im) := by
  rw [branchCutoff, contactSum_eq, contactDensity_eq, cutoff,
    intervalIntegral.integral_of_le hab, add_im, mul_add, ofReal_add]

/-- Real local corrections drop out before either endpoint is removed. -/
lemma branchCutoff_of_real (g : ℝ) (f : ℝ → ℂ) {a : ℝ} (b : ℝ)
    (hr : (correction s c N a).im = 0) :
    branchCutoff g f s c N a b = contactSum (volume.restrict (Ioc a b)) g f := by
  simp [branchCutoff, contactDensity_eq, hr]

/-- The endpoint filters may be correlated. The real and imaginary local
coefficients receive the same branch prescription as the bulk integral. -/
lemma branchCutoff_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a b : ι → ℝ} (g : ℝ) (hr : IntervalIntegrable (remainder f s c N) volume 0 1)
    (ht : IntegrableOn f (Ioi 1)) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => branchCutoff g f s c N (a n) (b n)) l
      (𝓝 (ofReal (-2 * g * (value f s c N).im))) := by
  have h := (continuous_im.tendsto _).comp (tendsto_cutoff hr ht ha hb)
  refine ((continuous_ofReal.tendsto _).comp (h.const_mul (-2 * g))).congr' ?_
  filter_upwards [ha.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)),
    hb.eventually (eventually_ge_atTop 1)] with n an bn
  exact (branchCutoff_eq g f s c N ((le_of_lt an).trans bn)).symm

/-!
## C. Logarithmic endpoint
-/

/-- Removing the constant coefficient of exp(−zt) makes the quotient by t
continuous after filling in the derivative at zero. -/
lemma logKernel_remainder (z : ℂ) :
    IntervalIntegrable (remainder (DampedMoment.kernel 0 z) 0 (fun _ => 1) 1) volume 0 1 := by
  let E (t : ℝ) := exp (-(z * t))
  have h : Continuous (dslope E 0) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    unfold E
    constructor <;> fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (h.intervalIntegrable 0 1)).congr_fun_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [dslope_of_ne _ ht.1.ne', slope_def_module, E, real_smul, remainder,
    density, DampedMoment.kernel, cpow_neg]
  ring

/-- Positive real part supplies exponential decay in the past. -/
lemma logKernel_tail {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (DampedMoment.kernel 0 z) (Ioi 1) := by
  have hi := (DampedMoment.moment 0 hz).1.mono_set (Ioi_subset_Ioi zero_le_one)
  apply hi.norm.mono' (((DampedMoment.continuousOn_kernel 0 z).mono
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  simp only [DampedMoment.kernel, zero_sub, cpow_neg, cpow_one, norm_mul,
    norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht'),
    pow_zero, one_mul, neg_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht'.le)

/-- For a real unit coefficient, the late logarithm cancels between
branches at every positive cutoff. -/
lemma logKernel_contact {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a b : ι → ℝ} (g : ℝ) {z : ℂ} (hz : 0 < z.re)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l atTop) :
    Tendsto (fun n => contactSum (volume.restrict (Ioc (a n) (b n))) g
      (DampedMoment.kernel 0 z)) l
      (𝓝 (ofReal (-2 * g * (value (DampedMoment.kernel 0 z) 0 (fun _ => 1) 1).im))) := by
  refine (branchCutoff_tendsto g (logKernel_remainder z) (logKernel_tail hz) ha hb).congr'
    (.of_forall fun n => branchCutoff_of_real _ _ _ ?_)
  simp [correction, primitive]

/-!
## D. Energy dependence and the Abel limit
-/
open DampedMoment

private def difference (z : ℂ) (t : ℝ) := kernel 0 z t - kernel 0 1 t

private lemma difference_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (difference z) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa [remainder, Pi.sub_def, difference] using!
      (logKernel_remainder z).sub (logKernel_remainder 1)
  exact (logKernel_tail hz).sub (logKernel_tail (z := 1) (by simp))

private lemma difference_deriv {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w => ray (difference w)) (-z⁻¹) z := by
  let D (w : ℂ) (t : ℝ) := -kernel 1 w t
  have hv : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hz))
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (difference w) (volume.restrict (Ioi 0)) :=
    .of_forall fun w => ((continuousOn_kernel 0 w).sub
      (continuousOn_kernel 0 1)).aestronglyMeasurable measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ {w : ℂ | z.re/2 < w.re},
      ‖D w t‖ ≤ ‖kernel 1 (z.re/2 : ℝ) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    simp [D, kernel, norm_exp]
    exact mul_le_mul_of_nonneg_right (le_of_lt hw) (mem_Ioi.mp ht).le
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ {w : ℂ | z.re/2 < w.re},
      HasDerivAt (fun v => difference v t) (D w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w _
    apply (((((hasDerivAt_id' w).mul_const (t : ℂ)).neg.cexp).const_mul
      ((t : ℂ)^(0 - 1 : ℂ))).sub_const (kernel 0 1 t)).congr_deriv
    simp [D, kernel, cpow_neg]
    field_simp [ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne']
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hv hm
    (difference_integrable hz)
    ((integrableOn_kernel (a := 1) (by simp) hz).neg.aestronglyMeasurable)
    hb (integrableOn_kernel (a := 1) (by simp)
      (by simpa using half_pos hz : 0 < (↑(z.re/2) : ℂ).re)).norm hd).2
  apply h.congr_deriv
  rw [integral_neg, ← ray, laplace (by simp) hz]
  simp [cpow_neg]

/-- The energy-dependent part of the logarithmic moment, with the real
reference kernel at z = 1 subtracted. -/
lemma logKernel_difference {z : ℂ} (hz : 0 < z.re) :
    ray (fun t => kernel 0 z t - kernel 0 1 t) = -log z := by
  let U := {w : ℂ | 0 < w.re}
  let F (w : ℂ) := ray (difference w) + log w
  have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
    simpa using! (difference_deriv (z := w) hw).add
      (Complex.hasDerivAt_log (z := w) (mem_slitPlane_iff.mpr (.inl hw)))
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h := ho.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 0).isPreconnected
    (show DifferentiableOn ℂ F U from fun w hw =>
      (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (show (1 : ℂ) ∈ U by simp [U])
  apply eq_neg_of_add_eq_zero_left
  exact h.trans (by simp [F, difference, ray])

/-- Only the principal phase of the decay rate survives the branch sum. -/
lemma logKernel_im {z : ℂ} (hz : 0 < z.re) :
    (value (kernel 0 z) 0 (fun _ => 1) 1).im = -arg z := by
  have lim {w : ℂ} (hw : 0 < w.re) := tendsto_cutoff (logKernel_remainder w)
    (logKernel_tail hw) tendsto_id tendsto_inv_nhdsGT_zero
  have h := (lim hz).sub (lim (w := 1) (by simp))
  have hd := tendsto_integral (difference_integrable hz) tendsto_id tendsto_inv_nhdsGT_zero
  have eq : value (kernel 0 z) 0 (fun _ => 1) 1 - value (kernel 0 1) 0 (fun _ => 1) 1 =
      -log z := by
    refine Eq.trans (tendsto_nhds_unique_of_eventuallyEq h hd ?_) (logKernel_difference hz)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : uIcc t t⁻¹ ⊆ Ioi 0 := fun _ hx =>
      (lt_min (mem_Ioi.mp ht) (inv_pos.mpr ht)).trans_le hx.1
    have hi (w : ℂ) := ((continuousOn_kernel 0 w).mono hpos).intervalIntegrable (μ := volume)
    simp only [id_eq, cutoff, add_sub_add_right_eq_sub, difference, intervalIntegral.integral_sub
      (hi z) (hi 1)]
  have hr : (value (kernel 0 1) 0 (fun _ => 1) 1).im = 0 := by
    have hc : starRingEnd ℂ (value (kernel 0 1) 0 (fun _ => 1) 1) =
        value (kernel 0 1) 0 (fun _ => 1) 1 := by
      simp [value, correction, primitive, remainder, density, kernel, cpow_neg,
        intervalIntegral.integral_of_le zero_le_one, ← integral_conj, ← exp_conj]
    have := congrArg Complex.im hc
    rw [conj_im] at this
    exact neg_eq_self.mp this
  simpa [hr, log_im] using congrArg Complex.im eq

/-- The logarithmic contact has Abel value −πg at positive total energy. -/
lemma logKernel_abel (g : ℝ) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun ε : ℝ => ofReal (-2 * g *
      (value (kernel 0 (ε - I * K)) 0 (fun _ => 1) 1).im)) (𝓝[>] 0)
      (𝓝 (ofReal (-Real.pi * g))) := by
  have h : Tendsto (fun ε : ℝ => (ε : ℂ) - I * K) (𝓝[>] 0) (𝓝 (-(I * K))) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).sub_const (I * K)
  have hz : -(I * K) ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hK.ne'))
  have hl := (((continuousAt_arg hz).tendsto.comp h).neg.const_mul (-2 * g))
  rw [show arg (-(I * K)) = -(Real.pi / 2) by
    rw [mul_comm, ← mul_neg, arg_real_mul _ hK, arg_neg_I],
    show -2 * g * - -(Real.pi / 2) = -Real.pi * g by ring] at hl
  refine ((continuous_ofReal.tendsto _).comp hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [logKernel_im (by simpa using (mem_Ioi.mp he) : 0 < ((ε : ℂ) - I * K).re)]
  rfl

end QFT.InIn
