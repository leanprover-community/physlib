/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wightman
public import PhyslibAlpha.Mathematics.Analysis.SoftLimit

/-!
# Soft expansion of a scalar contraction

Bound the error in a two-point function when both modes are approximated.

## i. Overview

A mode after removal of its time envelope is sampled at `-k t` for negative
conformal time `t`. The approximation may oscillate down to zero momentum.
Only the difference of the two contractions has to converge.
The measure on time pairs can impose time ordering or correlate the endpoints.
Include any common mode envelopes in the weight.

## ii. Key results

- `SoftPair.window` gives a quadratic error on a fixed pair of time windows.
- `SoftPair.halfLine` needs an integrable weight on the full past half-line.

## iii. Table of contents

- A. Scaled modes and integration windows

## iv. References

The single-mode convention is that of `QFT.Wightman.modeSum`.
-/

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace QFT.Wightman

/-!
## A. Scaled modes and integration windows
-/

/-- A bounded reduced mode and its bounded leading approximation. -/
structure SoftPair (f a : ℝ → ℂ) : Prop where
  exact_cont : ContinuousOn f (Ioi 0)
  approx_cont : ContinuousOn a (Ioi 0)
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C ∧ ‖a x‖ ≤ C
  quadratic : (fun x => f x - a x) =O[𝓝[>] 0] fun x : ℝ => x ^ 2

/-- Single oscillator contribution evaluated at two scaled times. -/
def scaledPair (f : ℝ → ℂ) (k : ℝ) (t : ℝ × ℝ) :=
  f (-k * t.1) * conj (f (-k * t.2))

/-- A single common vacuum oscillator, with the second endpoint conjugated. -/
lemma scaledPair_eq_modeSum (f : ℝ → ℂ) (k : ℝ) (t : ℝ × ℝ) :
    scaledPair f k t = modeSum (fun _ : Unit => f (-k*t.1)) (fun _ => f (-k*t.2)) := by
  simp [modeSum, scaledPair]

namespace SoftPair

variable {f a : ℝ → ℂ} {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}

private lemma measurable {k : ℝ} (hk : 0 < k) (hc : ContinuousOn f (Ioi 0))
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0) : AEStronglyMeasurable (scaledPair f k) μ := by
  let S := (Iio (0 : ℝ)) ×ˢ (Iio (0 : ℝ))
  have h : ContinuousOn (scaledPair f k) S :=
    (hc.comp (continuousOn_const.mul continuousOn_fst)
      (fun _ (ht : _ ∈ S) => mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht.1)).mul
    (hc.comp (continuousOn_const.mul continuousOn_snd)
      (fun _ (ht : _ ∈ S) => mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht.2)).star
  rw [← Measure.restrict_eq_self_of_ae_mem (s := S) hμ]
  exact h.aestronglyMeasurable (measurableSet_Iio.prod measurableSet_Iio)

/-- Extend the local estimate to the whole positive axis by boundedness. -/
lemma bound (h : SoftPair f a) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ k : ℝ, 0 < k → ∀ t : ℝ × ℝ, t.1 < 0 → t.2 < 0 →
      ‖scaledPair f k t‖ ≤ B ∧ ‖scaledPair a k t‖ ≤ B ∧
      ‖scaledPair f k t - scaledPair a k t‖ ≤ D * (t.1^2 + t.2^2) * k^2 := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  obtain ⟨A,hA,ha⟩ := h.quadratic.exists_pos
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha.bound
  have hp := mem_Ioi.mp hδ
  let E := max A ((C+C)/δ^2)
  have he : 0 ≤ E := hA.le.trans (le_max_left _ _)
  have est (x : ℝ) (hx : 0 < x) : ‖f x - a x‖ ≤ E * x^2 := by
    by_cases hs : x < δ
    · have q : ‖f x - a x‖ ≤ A * ‖x^2‖ := hd (show x ∈ Ioo 0 δ from ⟨hx,hs⟩)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at q
      exact q.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · apply (norm_sub_le _ _).trans
      apply (add_le_add (hb x hx).1 (hb x hx).2).trans
      apply le_trans ((div_le_iff₀ (sq_pos_of_pos hp)).mp
        (show (C+C)/δ^2 ≤ E from le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (le_of_not_gt hs) 2) he
  refine ⟨C*C,C*E,by positivity,by positivity,?_⟩
  intro k hk t hx hy
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx
  have q := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hy
  obtain ⟨fx,ax⟩ := hb _ p
  obtain ⟨fy,ay⟩ := hb _ q
  simp only [scaledPair,norm_mul,RCLike.norm_conj]
  refine ⟨mul_le_mul fx fy (norm_nonneg _) hC,mul_le_mul ax ay (norm_nonneg _) hC,?_⟩
  rw [show f (-k*t.1)*conj (f (-k*t.2)) - a (-k*t.1)*conj (a (-k*t.2)) =
      f (-k*t.1)*conj (f (-k*t.2)-a (-k*t.2)) + (f (-k*t.1)-a (-k*t.1))*conj (a (-k*t.2))
      by rw [map_sub]; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,RCLike.norm_conj]
  apply (add_le_add (mul_le_mul fx (est _ q) (norm_nonneg _) hC)
    (mul_le_mul (est _ p) ay (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

/-- A fixed integrable vertex weight on bounded time windows retains the quadratic error. -/
lemma window (h : SoftPair f a) {L : ℝ}
    (hμ : ∀ᵐ t ∂μ, t.1 ∈ Ico (-L) 0 ∧ t.2 ∈ Ico (-L) 0) (hw : Integrable w μ) :
    (fun k => (∫ t, w t * scaledPair f k t ∂μ) - ∫ t, w t * scaledPair a k t ∂μ)
      =O[𝓝[>] 0] fun k : ℝ => k^2 := by
  obtain ⟨B,D,_,hD,hb⟩ := h.bound
  have hn := hμ.mono fun _ ht => And.intro ht.1.2 ht.2.2
  apply IsBigO.of_bound (D * (L^2 + L^2) * ∫ t, ‖w t‖ ∂μ)
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hi := hw.mul_bdd (c := B) (measurable hk h.approx_cont hn)
    (hn.mono fun t ht => (hb k hk t ht.1 ht.2).2.1)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_right_comm]
  refine (SoftLimit.error hi hw.norm (hw.aestronglyMeasurable.mul
    (measurable hk h.exact_cont hn)) ?_).2
  filter_upwards [hμ] with t ht
  rw [Pi.mul_apply,← mul_sub,norm_mul,mul_comm]
  have sq_le {x : ℝ} (hx : x ∈ Ico (-L) 0) : x^2 ≤ L^2 := by
    rw [← neg_sq x]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hx.2.le) (by linarith [hx.1]) 2
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (hb k hk t ht.1.2 ht.2.2).2.2.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (sq_le ht.1) (sq_le ht.2)) hD) (sq_nonneg _)

/-- On unbounded windows the same weight suffices for convergence of the error. -/
lemma halfLine (h : SoftPair f a) (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0)
    (hw : Integrable w μ) :
    Tendsto (fun k => (∫ t, w t * scaledPair f k t ∂μ) - ∫ t, w t * scaledPair a k t ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,D,_,_,hb⟩ := h.bound
  let F (k : ℝ) (t : ℝ × ℝ) := w t * scaledPair f k t
  let G (k : ℝ) (t : ℝ × ℝ) := w t * scaledPair a k t
  have hi (k : ℝ) (hk : 0 < k) : Integrable (F k) μ ∧ Integrable (G k) μ :=
    ⟨hw.mul_bdd (c := B) (measurable hk h.exact_cont hμ)
       (hμ.mono fun t ht => (hb k hk t ht.1 ht.2).1),
     hw.mul_bdd (c := B) (measurable hk h.approx_cont hμ)
       (hμ.mono fun t ht => (hb k hk t ht.1 ht.2).2.1)⟩
  have pos : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
  have lim : Tendsto (fun k => ∫ t, F k t - G k t ∂μ) (𝓝[>] 0) (𝓝 (∫ _t, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖w t‖ * (B+B))
      (pos.mono fun k hk => ((hi k hk).1.sub (hi k hk).2).aestronglyMeasurable)
      ?_ (hw.norm.mul_const _) ?_
    · filter_upwards [pos] with k hk
      filter_upwards [hμ] with t ht
      obtain ⟨u,v,_⟩ := hb k hk t ht.1 ht.2
      unfold F G
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add u v)) (norm_nonneg _)
    filter_upwards [hμ] with t ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun k : ℝ => ‖w t‖ * (D * (t.1^2 + t.2^2) * k^2))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [pos] with k hk
      unfold F G
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (hb k hk t ht.1 ht.2).2.2 (norm_nonneg _)
    · simpa using (show ContinuousWithinAt (fun k : ℝ => ‖w t‖ * (D * (t.1^2 + t.2^2) * k^2))
          (Ioi 0) 0 by fun_prop).tendsto
  rw [integral_zero] at lim
  apply lim.congr'
  filter_upwards [pos] with k hk
  exact integral_sub (hi k hk).1 (hi k hk).2

end SoftPair
end QFT.Wightman
