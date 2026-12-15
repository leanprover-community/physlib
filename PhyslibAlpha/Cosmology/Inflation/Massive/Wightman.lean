/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.WightmanCoefficients
public import PhyslibAlpha.Cosmology.Inflation.Massive.LateTime

/-!
# Heavy scalar exchange at soft momentum

## i. Overview

The time pair `(x,y)` denotes negative conformal times in operator order.
The greater contraction is `u(x) conj (u(y))`. Its leading kernel keeps both
time-ratio powers and the conjugate pair of momentum-dependent powers.

## ii. Key results

- `softPair` derives the hypotheses for integrated estimates from the
  normalized Schläfli solution.
- `window` replaces the exact greater kernel by `softGreater` with quadratic
  error for integrable vertex factors on fixed bounded windows.
- `halfLine` gives a vanishing error when the weight times the two time
  powers is absolutely integrable. Any regulator in the weight is fixed.

## iii. Table of contents

- A. Bounds for the reduced wave
- B. The greater kernel under the integral

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/abs/1703.10166),
  Eqs. (48)–(49) and (96)–(100). [ref: chen2017]
-/

open Complex Filter Set QFT.Wightman MeasureTheory Asymptotics
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Wightman

open Schlafli

variable {m k x y H L : ℝ} {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}

/-!
## A. Bounds for the reduced wave
-/

private lemma leading_norm (m : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖leading m x‖ ≤ ‖late m‖ + ‖late (-m)‖ := by
  apply (norm_add_le _ _).trans
  simp [norm_cpow_eq_rpow_re_of_pos hx,ix]

/-- The reduced heavy mode is bounded on the entire positive axis. -/
lemma global_bound (hm : m ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    ‖outgoing m x‖ ≤ C ∧ ‖leading m x‖ ≤ C := by
  obtain ⟨a,h⟩ := small_bound m
  obtain ⟨b,j⟩ := large_bound m hm
  let C := ‖factor‖*(|a|+|b|) + (‖late m‖+‖late (-m)‖)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro x hx
  have e : (edge x).re = 0 := by simp [edge]
  have q : ‖continuation m (edge x)‖ ≤ |a|+|b| := by
    by_cases r : ‖edge x‖ ≤ 1
    · exact (h _ e.ge (slitPlane_ne_zero (edge_slit hx)) r).trans
        ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have l : 1 ≤ Real.sqrt (2*‖edge x‖) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ 2*‖edge x‖ by linarith)
    have t : Real.sqrt (2*‖edge x‖)*‖continuation m (edge x)‖ ≤ b := by
      have lim : Tendsto (fun ε : ℝ => (ε:ℂ)+edge x) (𝓝[>] 0)
          (𝓝[rightSide] (edge x)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using ((continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))).add_const (edge x)
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          simpa [rightSide,e] using (mem_Ioi.mp hε).le
      have p := (tendsto_nhdsWithin_iff.mp lim).1.norm
      apply le_of_tendsto ((p.const_mul 2).sqrt.mul
        (((continuation_cont m (edge_slit hx)).tendsto.comp lim).norm))
      filter_upwards [self_mem_nhdsWithin,p.eventually
        (lt_mem_nhds (by linarith : 1/2 < ‖edge x‖))] with ε hε hε'
      rw [Function.comp_apply]
      exact j _ (by simpa [e] using mem_Ioi.mp hε) hε'.le
    exact (le_mul_of_one_le_left (norm_nonneg _) l).trans
      (t.trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg _))))
  constructor
  · rw [outgoing,norm_mul]
    exact (mul_le_mul_of_nonneg_left q (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (leading_norm m hx).trans (le_add_of_nonneg_left (by positivity))

/-- The reduced heavy mode and its two powers satisfy the soft pair estimates. -/
lemma softPair (hm : m ≠ 0) : SoftPair (outgoing m) (leading m) := by
  refine ⟨?_, ?_, global_bound hm, quadratic_error hm⟩
  · intro x hx
    exact (continuousAt_const.mul (edge_equation m hm hx).1.continuousAt).continuousWithinAt
  intro x hx
  have d (u : ℝ) : ContinuousAt (fun t : ℝ => late u * (t : ℂ)^ix u) x :=
    continuousAt_const.mul (continuous_ofReal.continuousAt.cpow
      continuousAt_const (mem_slitPlane_iff.mpr (.inl hx)))
  exact ((d m).add (d (-m))).continuousWithinAt

/-!
## B. The greater kernel under the integral
-/

/-- Common time dependence of the two mode amplitudes. -/
def envelope (x y : ℝ) := (-x)^((3:ℝ)/2) * (-y)^((3:ℝ)/2)

/-- Leading greater function with the Hubble scale and time powers restored. -/
def softGreater (H k m x y : ℝ) : ℂ :=
  ↑(H^2 * envelope x y) * reducedGreater k m x y

lemma softGreater_swap (H : ℝ) (hk : 0 < k) (hm : 0 < m) (hx : x < 0) (hy : y < 0) :
    softGreater H k m y x = conj (softGreater H k m x y) := by
  rw [softGreater, softGreater, reducedGreater_swap hk hm hx hy, map_mul, conj_ofReal,
    show envelope y x = envelope x y from mul_comm _ _]

/-- The overall phase cancels and each endpoint contributes one time power. -/
lemma greater_eq (H : ℝ) (hk : 0 < k) (hm : m ≠ 0) (hx : x < 0) (hy : y < 0) :
    greater H k (9/4 + m^2) x y =
      ↑(H^2 * envelope x y) * scaledPair (outgoing m) k (x,y) := by
  have p {t : ℝ} (ht : t < 0) :
      power (3/2) t = ↑((-t)^((3:ℝ)/2)) := by
    rw [ofReal_cpow (neg_pos.mpr ht).le, power]
    push_cast
    rfl
  rw [greater, mode_eq_schlafli hk hm hx, mode_eq_schlafli hk hm hy, Schlafli.mode,
    Schlafli.mode, p hx, p hy]
  simp only [scaledPair, envelope, map_mul, map_neg, conj_ofReal, ofReal_mul, ofReal_pow]
  ring

private def weighted (H : ℝ) (w : ℝ × ℝ → ℂ) (t : ℝ × ℝ) :=
  w t * ↑(H^2 * envelope t.1 t.2)

private lemma weight_integrable (H : ℝ) (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0)
    (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun t => ‖w t‖ * envelope t.1 t.2) μ) :
    Integrable (weighted H w) μ := by
  have hc : Continuous (fun t : ℝ × ℝ => (↑(H^2 * envelope t.1 t.2) : ℂ)) := by
    unfold envelope
    fun_prop (disch := norm_num)
  apply (hi.mul_const (H^2)).mono' (hw.mul hc.aestronglyMeasurable)
  filter_upwards [hμ] with t ht
  have hx := neg_pos.mpr ht.1
  have hy := neg_pos.mpr ht.2
  simp only [Pi.mul_apply,norm_mul,norm_real,Real.norm_eq_abs,envelope]
  simp only [abs_of_nonneg (by positivity : 0 ≤ H^2),
    abs_of_nonneg (by positivity : 0 ≤ (-t.1)^((3:ℝ)/2)),
    abs_of_nonneg (by positivity : 0 ≤ (-t.2)^((3:ℝ)/2))]
  exact le_of_eq (by ring)

private lemma integral_eq (H : ℝ) (hk : 0 < k) (hm : 0 < m)
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0) :
    (∫ t, weighted H w t * scaledPair (outgoing m) k t ∂μ) -
      (∫ t, weighted H w t * scaledPair (leading m) k t ∂μ) =
    (∫ t, w t * greater H k (9/4 + m^2) t.1 t.2 ∂μ) -
      (∫ t, w t * softGreater H k m t.1 t.2 ∂μ) := by
  congr 1
  · apply integral_congr_ae
    filter_upwards [hμ] with t ht
    rw [weighted, mul_assoc, greater_eq H hk hm.ne' ht.1 ht.2]
  apply integral_congr_ae
  filter_upwards [hμ] with t ht
  rw [weighted, mul_assoc, softGreater, ← split hk hm ht.1 ht.2]

/-- Quadratic soft error for two fixed time windows, including the future endpoint as a limit. -/
lemma window (H : ℝ) (hm : 0 < m)
    (hμ : ∀ᵐ t ∂μ, t.1 ∈ Ico (-L) 0 ∧ t.2 ∈ Ico (-L) 0) (hw : Integrable w μ) :
    (fun k => (∫ t, w t * greater H k (9/4 + m^2) t.1 t.2 ∂μ) -
      ∫ t, w t * softGreater H k m t.1 t.2 ∂μ) =O[𝓝[>] 0] fun k : ℝ => k^2 := by
  have hn := hμ.mono fun _ ht => And.intro ht.1.2 ht.2.2
  have hi : Integrable (fun t => ‖w t‖ * envelope t.1 t.2) μ := by
    let P := L^((3:ℝ)/2)
    apply hw.norm.mul_bdd (c := P * P)
    · apply Continuous.aestronglyMeasurable
      unfold envelope
      fun_prop (disch := norm_num)
    filter_upwards [hμ] with t ht
    have b {x : ℝ} (hx : x ∈ Ico (-L) 0) : ‖(-x)^((3:ℝ)/2)‖ ≤ P := by
      have hn := neg_pos.mpr hx.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow hn.le (by linarith [hx.1]) (by norm_num)
    rw [envelope,norm_mul]
    exact mul_le_mul (b ht.1) (b ht.2) (norm_nonneg _) ((norm_nonneg _).trans (b ht.1))
  apply ((softPair hm.ne').window hμ
    (weight_integrable H hn hw.aestronglyMeasurable hi)).congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with k hk using integral_eq H hk hm hn

/-- Integrated soft decomposition over the full past with an integrable time moment. -/
lemma halfLine (H : ℝ) (hm : 0 < m)
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0) (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun t => ‖w t‖ * envelope t.1 t.2) μ) :
    Tendsto (fun k => (∫ t, w t * greater H k (9/4 + m^2) t.1 t.2 ∂μ) -
      ∫ t, w t * softGreater H k m t.1 t.2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  apply ((softPair hm.ne').halfLine hμ (weight_integrable H hμ hw hi)).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk using integral_eq H hk hm hμ

end Cosmology.Inflation.Massive.Wightman
