/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.DistOfFunction
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import PhyslibAlpha.Electromagnetism.PointParticle.ScreenedPotential.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Physlib.SpaceAndTime.Space.Integrals.Basic
/-!

# The screened potential as a distribution

The screened potential as the solution for a point source.

## i. Overview

The potential `φ = Q exp (-k r) / (4 π ε₀ r)` of a point charge `Q` in a plasma is singular at the
position of the charge. As a distribution on space it satisfies `(-Δ + k²) φ = (Q / ε₀) δ`, where
`δ` is the Dirac distribution at the charge. For `k = 0` this is Poisson's equation for the Coulomb
potential, whose electromagnetic potential Physlib gives as
`Electromagnetism.TempDistElectromagneticPotential.threeDimPointParticle`.

The proof has two steps. The gradient of `φ` as a distribution is the integrable function found by
differentiation away from the charge. The divergence of this function is calculated by integration
along rays, where the boundary term at the charge gives the Dirac distribution.

## ii. Key results

- `Electromagnetism.screenedPotentialDistribution` : The screened potential as a distribution.
- `Electromagnetism.screenedPotentialDistribution_equation` : The equation with a point charge.

## iii. Table of contents

- A. The radial functions
- B. The gradient
- C. The divergence
- D. The equation for the screened potential

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 2.2 on page 7: the linearized equation (2.2.5), its radial form
  (2.2.6) and the Debye–Hückel potential (2.2.9). [ref: gurnett_bhattacharjee_2017]
* D. R. Nicholson, Introduction to Plasma Theory, Wiley, 1983, Section 1.2 on pages 2 and 3:
  Poisson's equation with the test charge (1.1) and the shielded potential (1.8), in Gaussian
  units. [ref: nicholson_1983]
-/

@[expose] public section

namespace Electromagnetism

open Space InnerProductSpace MeasureTheory SchwartzMap Physlib Physlib.Distribution
  Filter Topology

/-!

## A. The radial functions

-/

/-- The function `exp (-k r) / r`. -/
private noncomputable def yukawa (k r : ℝ) : ℝ := Real.exp (-(k * r)) / r

/-- The derivative of `exp (-k r) / r` divided by `r`. -/
private noncomputable def yukawaSlope (k r : ℝ) : ℝ := -((1 + k * r) * Real.exp (-(k * r))) / r ^ 3

variable {k r : ℝ}

/-- The number `(1 + k r) exp (-k r)` lies between zero and one for `k r ≥ 0`. -/
private lemma one_add_mul_exp_le (hk : 0 ≤ k) (hr : 0 ≤ r) :
    0 ≤ (1 + k * r) * Real.exp (-(k * r)) ∧ (1 + k * r) * Real.exp (-(k * r)) ≤ 1 := by
  have h : 0 ≤ k * r := mul_nonneg hk hr
  refine ⟨by positivity, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), add_comm]
  exact Real.add_one_le_exp _

/-- The function `exp (-k r) / r` is at most `1 / r` in absolute value. -/
private lemma abs_yukawa_le (hk : 0 ≤ k) (hr : 0 ≤ r) : |yukawa k r| ≤ r⁻¹ := by
  have h : 0 ≤ k * r := mul_nonneg hk hr
  rw [yukawa, abs_div, abs_of_nonneg hr, abs_of_pos (Real.exp_pos _), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hr) (Real.exp_le_one_iff.mpr (by linarith))

/-- The derivative of `exp (-k r) / r`, divided by `r`, is at most `1 / r³` in absolute value. -/
private lemma abs_yukawaSlope_le (hk : 0 ≤ k) (hr : 0 ≤ r) : |yukawaSlope k r| ≤ (r ^ 3)⁻¹ := by
  obtain ⟨h0, h1⟩ := one_add_mul_exp_le hk hr
  rw [yukawaSlope, abs_div, abs_neg, abs_of_nonneg h0, abs_of_nonneg (pow_nonneg hr 3),
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) h1

/-- The derivative of `exp (-k r) / r` is `r` times the function `yukawaSlope`. -/
private lemma hasDerivAt_yukawa (hr : r ≠ 0) :
    HasDerivAt (yukawa k) (r * yukawaSlope k r) r := by
  have h1 : HasDerivAt (fun r => Real.exp (-(k * r))) (Real.exp (-(k * r)) * -(k * 1)) r :=
    (((hasDerivAt_id r).const_mul k).neg).exp
  refine (h1.fun_div (hasDerivAt_id r) hr).congr_deriv ?_
  simp only [yukawaSlope, id]
  field_simp
  ring

/-!

## B. The gradient

-/

/-- The distance from the origin, regularized by a length `ε`. -/
private noncomputable def softNorm (ε : ℝ) (x : Space) : ℝ := √(‖x‖ ^ 2 + ε ^ 2)

/-- The softened distance from the origin is at least the distance. -/
private lemma norm_le_softNorm (ε : ℝ) (x : Space) : ‖x‖ ≤ softNorm ε x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))

/-- The softened distance from the origin is positive for `ε > 0`. -/
private lemma softNorm_pos {ε : ℝ} (hε : 0 < ε) (x : Space) : 0 < softNorm ε x :=
  Real.sqrt_pos.mpr (by positivity)

/-- The gradient of the screened potential as a function of the softened distance is the position
times the function `yukawaSlope`. -/
private lemma hasFDerivAt_yukawa_softNorm {ε : ℝ} (hε : 0 < ε) (x : Space) :
    HasFDerivAt (fun x => yukawa k (softNorm ε x))
      (yukawaSlope k (softNorm ε x) • innerSL ℝ x) x := by
  have hpos := softNorm_pos hε x
  have h1 : HasFDerivAt (fun x : Space => ‖x‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
  have h2 := h1.sqrt (by positivity)
  refine ((hasDerivAt_yukawa (k := k) hpos.ne').comp_hasFDerivAt x h2).congr_fderiv ?_
  ext w
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change softNorm ε x * yukawaSlope k (softNorm ε x) *
    (1 / (2 * softNorm ε x) * (2 * innerSL ℝ x w)) = _
  field_simp

/-- The screened potential as a function of position is measurable. -/
private lemma measurable_yukawa_norm : Measurable fun x : Space => yukawa k ‖x‖ := by
  unfold yukawa
  fun_prop

/-- The screened potential is bounded by powers of the distance in a way that makes it a
distribution. -/
private lemma isDistBounded_yukawa (hk : 0 ≤ k) :
    IsDistBounded fun x : Space => yukawa k ‖x‖ :=
  (IsDistBounded.inv (d := 3)).mono measurable_yukawa_norm.aestronglyMeasurable fun x => by
    rw [Real.norm_eq_abs, norm_inv, norm_norm]
    exact abs_yukawa_le hk (norm_nonneg x)

/-- The gradient of the screened potential is bounded by powers of the distance in a way that makes
it a distribution. -/
private lemma isDistBounded_yukawaSlope (hk : 0 ≤ k) :
    IsDistBounded fun x : Space => yukawaSlope k ‖x‖ • basis.repr x := by
  refine (IsDistBounded.inv_pow_smul_repr_self (d := 3) 3 (by norm_num)).mono ?_ fun x => ?_
  · have h : Measurable fun x : Space => yukawaSlope k ‖x‖ • basis.repr x := by
      unfold yukawaSlope
      fun_prop
    exact h.aestronglyMeasurable
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_pow, norm_inv, norm_norm, inv_pow]
    exact mul_le_mul_of_nonneg_right (abs_yukawaSlope_le hk (norm_nonneg x)) (norm_nonneg _)

/-- Bounds for the softened potential and its derivative in the direction `y`. They do not depend on
`ε` and are integrable at the origin. -/
private lemma abs_soft_le (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) {x : Space} (hx : x ≠ 0) (y : Space) :
    |yukawa k (softNorm ε x)| ≤ ‖x‖⁻¹ ∧
      |yukawaSlope k (softNorm ε x) * ⟪x, y⟫_ℝ| ≤ ‖x‖ ^ (-2 : ℤ) * ‖y‖ := by
  have hn := norm_pos_iff.mpr hx
  have hle := norm_le_softNorm ε x
  have hpos := softNorm_pos hε x
  refine ⟨(abs_yukawa_le hk hpos.le).trans (inv_anti₀ hn hle), ?_⟩
  rw [abs_mul]
  have h1 : |yukawaSlope k (softNorm ε x)| ≤ (‖x‖ ^ 3)⁻¹ :=
    (abs_yukawaSlope_le hk hpos.le).trans (inv_anti₀ (by positivity) (by gcongr))
  calc _ ≤ (‖x‖ ^ 3)⁻¹ * (‖x‖ * ‖y‖) := by
        gcongr
        exact abs_real_inner_le_norm x y
    _ = _ := by
        rw [zpow_neg, zpow_ofNat]
        field_simp

/-- Integration by parts for the regularized potential. -/
private lemma integral_soft_by_parts (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) (η : 𝓢(Space, ℝ))
    (y : Space) : ∫ x, yukawa k (softNorm ε x) * fderiv ℝ η x y =
      -∫ x, yukawaSlope k (softNorm ε x) * ⟪x, y⟫_ℝ * η x := by
  have hcU : Continuous fun x => yukawa k (softNorm ε x) :=
    (fun x => (hasFDerivAt_yukawa_softNorm hε x).continuousAt : ∀ x, ContinuousAt _ x)
      |> continuous_iff_continuousAt.mpr
  have hcs : Continuous (softNorm ε) := by
    unfold softNorm
    fun_prop
  have hcV : Continuous fun x => yukawaSlope k (softNorm ε x) * ⟪x, y⟫_ℝ := by
    unfold yukawaSlope
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_) (by fun_prop)
    exact pow_ne_zero _ (softNorm_pos hε x).ne'
  have hbU : IsDistBounded fun x : Space => yukawa k (softNorm ε x) := by
    refine (IsDistBounded.const (d := 3) (ε⁻¹ : ℝ)).mono hcU.aestronglyMeasurable fun x => ?_
    have hle : ε ≤ softNorm ε x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact (abs_yukawa_le hk (softNorm_pos hε x).le).trans (inv_anti₀ hε hle)
  have hbV : IsDistBounded fun x : Space => yukawaSlope k (softNorm ε x) * ⟪x, y⟫_ℝ := by
    refine (((IsDistBounded.pow (d := 3) (-2) (by norm_num)).mul_const_fun ‖y‖)).mono
      hcV.aestronglyMeasurable fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact (abs_soft_le hk hε hx y).2
  have hfd (x : Space) : fderiv ℝ (fun x => yukawa k (softNorm ε x)) x y =
      yukawaSlope k (softNorm ε x) * ⟪x, y⟫_ℝ := by
    rw [(hasFDerivAt_yukawa_softNorm hε x).fderiv]
    rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun x => yukawa k (softNorm ε x)) (g := η) (v := y) ?_ ?_ ?_
    (fun x _ => (hasFDerivAt_yukawa_softNorm hε x).differentiableAt)
    (fun x _ => η.differentiable x)
  · simpa only [hfd] using h
  · simp only [hfd]
    exact (hbV.integrable_space_mul η).congr (Eventually.of_forall fun x => mul_comm _ _)
  · exact (hbU.integrable_space_fderiv_mul η y).congr (Eventually.of_forall fun x => mul_comm _ _)
  · exact (hbU.integrable_space_mul η).congr (Eventually.of_forall fun x => mul_comm _ _)

/-- Integration by parts for the singular potential. -/
private lemma integral_yukawa_by_parts (hk : 0 ≤ k) (η : 𝓢(Space, ℝ)) (y : Space) :
    ∫ x, yukawa k ‖x‖ * fderiv ℝ η x y = -∫ x, yukawaSlope k ‖x‖ * ⟪x, y⟫_ℝ * η x := by
  have hne : ∀ᵐ x : Space, x ≠ 0 := Measure.ae_ne volume 0
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hlim {x : Space} : Tendsto (fun n : ℕ => softNorm (1 / ((n : ℝ) + 1)) x) atTop (𝓝 ‖x‖) := by
    have h := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_add (‖x‖ ^ 2)).sqrt
    simpa [softNorm, Real.sqrt_sq (norm_nonneg x)] using h
  have hcont {x : Space} (hx : x ≠ 0) : ContinuousAt (yukawa k) ‖x‖ ∧
      ContinuousAt (yukawaSlope k) ‖x‖ := by
    have hn := norm_ne_zero_iff.mpr hx
    refine ⟨(hasDerivAt_yukawa hn).continuousAt, ?_⟩
    unfold yukawaSlope
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 hn)
  have hmU (n : ℕ) : AEStronglyMeasurable (fun x => yukawa k (softNorm (1 / ((n : ℝ) + 1)) x) *
      fderiv ℝ η x y) volume := by
    have h : Measurable fun x : Space => yukawa k (softNorm (1 / ((n : ℝ) + 1)) x) := by
      unfold yukawa softNorm
      fun_prop
    exact h.aestronglyMeasurable.mul
      (((η.smooth 1).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable
  have hmV (n : ℕ) : AEStronglyMeasurable (fun x =>
      yukawaSlope k (softNorm (1 / ((n : ℝ) + 1)) x) * ⟪x, y⟫_ℝ * η x) volume := by
    have h : Measurable fun x : Space => yukawaSlope k (softNorm (1 / ((n : ℝ) + 1)) x) := by
      unfold yukawaSlope softNorm
      fun_prop
    exact (h.mul (by fun_prop)).aestronglyMeasurable.mul η.continuous.aestronglyMeasurable
  have hU := tendsto_integral_of_dominated_convergence (fun x : Space =>
      ‖fderiv ℝ η x y * ‖x‖⁻¹‖) hmU
    ((IsDistBounded.inv (d := 3)).integrable_space_fderiv_mul η y).norm
    (fun n => hne.mono fun x hx => by
      rw [norm_mul, norm_mul, mul_comm, Real.norm_eq_abs (yukawa _ _), norm_inv, norm_norm]
      exact mul_le_mul_of_nonneg_left (abs_soft_le hk (hε n) hx y).1 (norm_nonneg _))
    (hne.mono fun x hx => ((hcont hx).1.tendsto.comp hlim).mul_const (fderiv ℝ η x y))
  have hV := tendsto_integral_of_dominated_convergence (fun x : Space =>
      ‖η x * (‖x‖ ^ (-2 : ℤ) * ‖y‖)‖) hmV
    (((IsDistBounded.pow (d := 3) (-2) (by norm_num)).mul_const_fun
      ‖y‖).integrable_space_mul η).norm
    (fun n => hne.mono fun x hx => by
      rw [norm_mul, norm_mul _ (_ * _), mul_comm, Real.norm_eq_abs (yukawaSlope _ _ * _),
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (-2 : ℤ) * ‖y‖)]
      exact mul_le_mul_of_nonneg_left (abs_soft_le hk (hε n) hx y).2 (norm_nonneg _))
    (hne.mono fun x hx =>
      (((hcont hx).2.tendsto.comp hlim).mul_const ⟪x, y⟫_ℝ).mul_const (η x))
  refine tendsto_nhds_unique hU ?_
  simp only [integral_soft_by_parts hk (hε _)]
  exact hV.neg

/-- The gradient of the screened potential as a distribution is given by its gradient away from the
origin. -/
private lemma distGrad_yukawa (hk : 0 ≤ k) :
    ∇ᵈ (distOfFunction (fun x : Space => yukawa k ‖x‖) (isDistBounded_yukawa hk)) =
      distOfFunction (fun x : Space => yukawaSlope k ‖x‖ • basis.repr x)
        (isDistBounded_yukawaSlope hk) := by
  refine distGrad_eq_of_inner _ _ fun η y => ?_
  have h := integral_yukawa_by_parts hk η y
  rw [fderivD_apply, distOfFunction_apply, distOfFunction_inner]
  change -∫ x, fderiv ℝ η x y • yukawa k ‖x‖ = _
  simp only [smul_eq_mul, mul_comm (fderiv ℝ η _ y)]
  rw [h, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_left, LinearIsometryEquiv.inner_map_map]
  ring

/-!

## C. The divergence

-/

/-- The restriction of a test function to a line through the origin is a test function. -/
private lemma exists_schwartz_line (η : 𝓢(Space, ℝ)) {n : Space} (hn : ‖n‖ = 1) :
    ∃ ψ : 𝓢(ℝ, ℝ), ∀ a, ψ a = η (a • n) := by
  have hg : (fun a : ℝ => a • n).HasTemperateGrowth :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight n).hasTemperateGrowth
  have hanti : AntilipschitzWith 1 fun a : ℝ => a • n :=
    AntilipschitzWith.of_le_mul_dist fun a b => by
      rw [_root_.dist_eq_norm (a • n), ← sub_smul, norm_smul, hn, mul_one, NNReal.coe_one, one_mul,
        _root_.dist_eq_norm]
  exact ⟨compCLMOfAntilipschitz ℝ hg hanti η, fun a => rfl⟩

/-- The integral along a ray. The boundary term is the value at the origin. -/
private lemma integral_ray (hk : 0 ≤ k) (η : 𝓢(Space, ℝ)) {n : Space} (hn : ‖n‖ = 1) :
    ∫ r in Set.Ioi (0 : ℝ), (-((1 + k * r) * Real.exp (-(k * r))) * deriv (fun a => η (a • n)) r +
      k ^ 2 * (r * Real.exp (-(k * r))) * η (r • n)) = η 0 := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_line η hn
  have hfun : (fun a => η (a • n)) = ψ := funext fun a => (hψ a).symm
  have hle {r : ℝ} (hr : 0 < r) := one_add_mul_exp_le hk hr.le
  have hd (r : ℝ) : HasDerivAt (fun r => -((1 + k * r) * Real.exp (-(k * r))) * ψ r)
      (-((1 + k * r) * Real.exp (-(k * r))) * deriv ψ r +
        k ^ 2 * (r * Real.exp (-(k * r))) * ψ r) r := by
    have h1 : HasDerivAt (fun r => Real.exp (-(k * r))) (Real.exp (-(k * r)) * -(k * 1)) r :=
      (((hasDerivAt_id r).const_mul k).neg).exp
    have h2 : HasDerivAt (fun r => 1 + k * r) (k * 1) r :=
      ((hasDerivAt_id r).const_mul k).const_add 1
    refine ((h2.fun_mul h1).fun_neg.fun_mul (ψ.differentiableAt (x := r)).hasDerivAt).congr_deriv ?_
    ring
  have hi1 : IntegrableOn (fun r => -((1 + k * r) * Real.exp (-(k * r))) * deriv ψ r)
      (Set.Ioi 0) := by
    have hψ' : Integrable (deriv ψ) := (derivCLM ℝ ℝ ψ).integrable
    refine hψ'.norm.integrableOn.mono'
      ((by fun_prop : Measurable fun r =>
        -((1 + k * r) * Real.exp (-(k * r)))).aestronglyMeasurable.mul
        hψ'.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (hle hr).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle hr).2
  have hi2 : IntegrableOn (fun r => k ^ 2 * (r * Real.exp (-(k * r))) * ψ r) (Set.Ioi 0) := by
    refine ((ψ.integrable.norm.const_mul k).integrableOn (s := Set.Ioi 0)).mono'
      ((by fun_prop : Continuous fun r => k ^ 2 * (r * Real.exp (-(k * r))) * ψ
        r).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : (0 : ℝ) < r := hr
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [(hle hr').2, Real.exp_pos (-(k * r)), mul_nonneg hk (Real.exp_pos (-(k * r))).le]
  have h0 : Tendsto (fun r => -((1 + k * r) * Real.exp (-(k * r))) * ψ r) atTop (𝓝 0) := by
    have hz : Tendsto (fun r => ‖ψ r‖) atTop (𝓝 0) := by
      simpa using (ψ.toZeroAtInfty.zero_at_infty'.mono_left atTop_le_cocompact).norm
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (hle hr).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle hr).2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun r _ => hd r) (hi1.add hi2) h0
  rw [hfun]
  simp only [← hψ]
  rw [h, ← zero_smul ℝ n, ← hψ]
  simp

/-- The weak form of the equation for `exp (-k r) / r`. -/
private lemma integral_inner_yukawaSlope (hk : 0 ≤ k) (η : 𝓢(Space, ℝ)) :
    (∫ x, ⟪yukawaSlope k ‖x‖ • basis.repr x, ∇ η x⟫_ℝ) + ∫ x, k ^ 2 * yukawa k ‖x‖ * η x =
      4 * Real.pi * η 0 := by
  have hi1 : Integrable fun x : Space => ⟪yukawaSlope k ‖x‖ • basis.repr x, ∇ η x⟫_ℝ := by
    have h : (fun x : Space => ⟪yukawaSlope k ‖x‖ • basis.repr x, ∇ η x⟫_ℝ) = fun x =>
        ∑ i, fderiv ℝ η x (basis i) * (yukawaSlope k ‖x‖ • basis.repr x) i := by
      funext x
      rw [PiLp.inner_apply]
      simp [Space.grad_apply, Space.deriv_eq]
    rw [h]
    exact integrable_finsetSum _ fun i _ =>
      ((isDistBounded_yukawaSlope hk).pi_comp i).integrable_space_fderiv_mul η (basis i)
  have hi2 : Integrable fun x : Space => k ^ 2 * yukawa k ‖x‖ * η x :=
    (((isDistBounded_yukawa hk).const_mul_fun (k ^ 2)).integrable_space_mul η).congr
      (Eventually.of_forall fun x => mul_comm _ _)
  rw [← integral_add hi1 hi2]
  refine (integral_volume_eq_spherical_integral _ (hi1.add hi2)).trans ?_
  have hray (n : Metric.sphere (0 : Space) 1) : ∫ r : Set.Ioi (0 : ℝ), (r.1 ^ (3 - 1)) •
      (⟪yukawaSlope k ‖r.1 • n.1‖ • basis.repr (r.1 • n.1), ∇ η (r.1 • n.1)⟫_ℝ +
        k ^ 2 * yukawa k ‖r.1 • n.1‖ * η (r.1 • n.1)) ∂(.comap Subtype.val volume) = η 0 := by
    have hn : ‖n.1‖ = 1 := by simp
    rw [← integral_ray hk η hn, ← integral_subtype_comap measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have hr : (0 : ℝ) < r.1 := r.2
    have hnorm : ‖r.1 • n.1‖ = r.1 := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
    have hg := grad_inner_space_unit_vector (r.1 • n.1) η η.differentiable
    rw [hnorm, inv_smul_smul₀ hr.ne', real_inner_comm, real_inner_smul_left] at hg
    simp only [hnorm, smul_eq_mul, real_inner_smul_left, ← hg]
    simp only [yukawa, yukawaSlope]
    field_simp
  refine (integral_congr_ae (Eventually.of_forall hray)).trans ?_
  rw [integral_const, Measure.toSphere_real_apply_univ, finrank_eq_dim, smul_eq_mul,
    volume_metricBall_three_real]
  push_cast
  ring

/-!

## D. The equation for the screened potential

-/

variable {𝓕 : FreeSpace} {Q : ℝ}

/-- The screened potential of a point charge is `Q / (4 π ε₀)` times the function `exp (-k r) / r`.
-/
private lemma screenedPotential_eq (r : ℝ) :
    screenedPotential 𝓕 Q k r = Q / (4 * Real.pi * 𝓕.ε₀) * yukawa k r := by
  rw [screenedPotential, yukawa, div_mul_div_comm]

/-- The screened potential is bounded by a multiple of `1 / r`, so that it defines a
distribution. -/
lemma isDistBounded_screenedPotential (𝓕 : FreeSpace) (Q : ℝ) (hk : 0 ≤ k) :
    IsDistBounded fun x : Space => screenedPotential 𝓕 Q k ‖x‖ := by
  simp only [screenedPotential_eq]
  exact (isDistBounded_yukawa hk).const_mul_fun _

/-- The potential `Q exp (-k r) / (4 π ε₀ r)` as a distribution on space. -/
noncomputable def screenedPotentialDistribution (𝓕 : FreeSpace) (Q : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Space →d[ℝ] ℝ :=
  distOfFunction (fun x : Space => screenedPotential 𝓕 Q k ‖x‖)
    (isDistBounded_screenedPotential 𝓕 Q hk)

/-- The screened potential satisfies `(-Δ + k²) φ = (Q / ε₀) δ` as a distribution on space. -/
lemma screenedPotentialDistribution_equation (𝓕 : FreeSpace) (Q : ℝ) (hk : 0 ≤ k) :
    k ^ 2 • screenedPotentialDistribution 𝓕 Q hk - Δᵈ (screenedPotentialDistribution 𝓕 Q hk) =
      (Q / 𝓕.ε₀) • diracDelta ℝ 0 := by
  have hε := 𝓕.ε₀_ne_zero
  have hπ := Real.pi_ne_zero
  have hdist : screenedPotentialDistribution 𝓕 Q hk = (Q / (4 * Real.pi * 𝓕.ε₀)) •
      distOfFunction (fun x : Space => yukawa k ‖x‖) (isDistBounded_yukawa hk) := by
    rw [← distOfFunction_mul_fun]
    simp only [screenedPotentialDistribution, screenedPotential_eq]
  have hΔ : Δᵈ (distOfFunction (fun x : Space => yukawa k ‖x‖) (isDistBounded_yukawa hk)) =
      ∇ᵈ ⬝ (distOfFunction (fun x : Space => yukawaSlope k ‖x‖ • basis.repr x)
        (isDistBounded_yukawaSlope hk)) := by
    rw [← distGrad_yukawa hk]
    rfl
  ext η
  have h := integral_inner_yukawaSlope hk η
  have hY : ∫ x, k ^ 2 * yukawa k ‖x‖ * η x = k ^ 2 * ∫ x, η x * yukawa k ‖x‖ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hY] at h
  rw [hdist, map_smul, hΔ]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, distDiv_ofFunction,
    distOfFunction_apply, diracDelta_apply]
  field_simp
  linear_combination Q * h

end Electromagnetism
