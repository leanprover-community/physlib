/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.TimeWindow
public import PhyslibAlpha.Mathematics.Analysis.SoftLimit

/-!
# A soft leg inside a time-ordered exchange

## i. Overview

Keep both hard vertices and the exchanged line fixed. Replace one extra
factor at the first vertex by a soft approximation. The error multiplier
is the sum of the absolute integrals of the four hard kernels. It is
independent of the soft parameter, even for an oscillating approximation.

## ii. Key results

- `mixed_error` propagates a uniform bound through a transfer vertex.
- `exchange_error` propagates it through both remaining time integrals.
- `exchange_tendsto` gives a vanishing difference of amplitudes.

## iii. Table of contents

- A. Transfer vertex
- B. Exchange

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/abs/1703.10166),
  Eqs. (74) and (96)–(100). [ref: chen2017]
-/

open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace QFT.InIn.Contour.TimeWindow

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {S T : Set ℝ} {U V : Center} {D : Line} {ε : ℝ}

/-!
## A. Transfer vertex
-/

/-- The two orientations each cost the total mass of the transfer window. -/
lemma mixed_error {K L : Line} (ht : ∀ᵐ y ∂ν, y ∈ T) (a : Branch)
    (hk : ∀ b, Regular (S ×ˢ T) (Function.uncurry (K a b)))
    (hl : ∀ b, Regular (S ×ˢ T) (Function.uncurry (L a b)))
    (he : ∀ b x, x ∈ S → ∀ y ∈ T, ‖K a b x y - L a b x y‖ ≤ ε)
    {x : ℝ} (hx : x ∈ S) :
    ‖mixed ν K a x - mixed ν L a x‖ ≤ ε * (2 * ν.real univ) := by
  have hi {M : Line} (b : Branch) (h : Regular (S ×ˢ T) (Function.uncurry (M a b))) :
      Integrable (fun y => b.phase * M a b x y) ν :=
    ((Regular.const b.phase).mul (h.comp (measurable_const.prodMk measurable_id)
      (t := T) (fun _ hy => ⟨hx, hy⟩))).integrable ht
  unfold mixed
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Branch, ε * ν.real univ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← integral_sub (hi b (hk b)) (hi b (hl b))]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ht] with y hy
      rw [← mul_sub, norm_mul]
      have hb : ‖b.phase‖ = 1 := by
        simp [Branch.phase, phase, apply_ite norm]
      rw [hb, one_mul]
      exact he b x hx y hy
    _ = _ := by rw [Branch.sum_eq]; ring

/-!
## B. Exchange
-/

/-- Sum of absolute hard contributions, before cancellation between branches. -/
def exchangeWeight (μ ν : Measure ℝ) (U V : Center) (D : Line) : ℝ :=
  ∑ b : Branch, ∑ a : Branch, ∫ p, ‖exchangeTerm U V D a b p‖ ∂μ.prod ν

/-- Multiply the first vertex by one additional leg. -/
def insertLeg (U F : Center) : Center := fun a x => U a x * F a x

/-- A single uniform leg error controls the complete two-vertex contour sum. -/
lemma exchange_error {F A : Center} (hs : ∀ᵐ x ∂μ, x ∈ S) (ht : ∀ᵐ y ∂ν, y ∈ T)
    (hu : ∀ a, Regular S (U a)) (hv : ∀ b, Regular T (V b))
    (hd : ∀ a b, Regular (S ×ˢ T) (Function.uncurry (D a b)))
    (hf : ∀ a, Regular S (F a)) (ha : ∀ a, Regular S (A a))
    (he : ∀ a x, x ∈ S → ‖F a x - A a x‖ ≤ ε) :
    ‖exchange μ ν (insertLeg U F) V D - exchange μ ν (insertLeg U A) V D‖ ≤
      ε * exchangeWeight μ ν U V D := by
  unfold exchange exchangeWeight
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hi {B : Center} (h : Regular S (B a)) :=
    exchange_integrable (U := insertLeg U B) hs ht a b ((hu a).mul h) (hv b) (hd a b)
  have hw := exchange_integrable hs ht a b (hu a) (hv b) (hd a b)
  refine (SoftLimit.error (hi (ha a)) hw.norm (hi (hf a)).aestronglyMeasurable ?_).2
  filter_upwards [prod_mem hs ht] with p hp
  have e : exchangeTerm (insertLeg U F) V D a b p -
      exchangeTerm (insertLeg U A) V D a b p =
      (F a p.1 - A a p.1) * exchangeTerm U V D a b p := by
    unfold exchangeTerm insertLeg
    ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right (he a _ hp.1) (norm_nonneg _)

/-- Soft matching through the ordered integral. The approximant itself need
not converge as the soft momentum tends to zero. -/
lemma exchange_tendsto {F A : ℝ → Center} {δ : ℝ → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ S) (ht : ∀ᵐ y ∂ν, y ∈ T)
    (hu : ∀ a, Regular S (U a)) (hv : ∀ b, Regular T (V b))
    (hd : ∀ a b, Regular (S ×ˢ T) (Function.uncurry (D a b)))
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ a, Regular S (F r a)) ∧
      (∀ a, Regular S (A r a)) ∧ (∀ a x, x ∈ S → ‖F r a x - A r a x‖ ≤ δ r)) :
    Tendsto (fun r => exchange μ ν (insertLeg U (F r)) V D -
      exchange μ ν (insertLeg U (A r)) V D) (𝓝[>] 0) (𝓝 0) := by
  have htend := hδ.mul_const (exchangeWeight μ ν U V D)
  rw [zero_mul] at htend
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
  filter_upwards [h] with r hr
  exact exchange_error hs ht hu hv hd hr.1 hr.2.1 hr.2.2

/-- Replace the kernel under a transfer integral in a three-vertex graph.
The two outer vertices may already include other mixed propagators. -/
lemma exchange_mixed_tendsto {ρ : Measure ℝ} [IsFiniteMeasure ρ] {W : Set ℝ}
    {K L : ℝ → Line} {δ : ℝ → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ S) (ht : ∀ᵐ y ∂ν, y ∈ T) (hw : ∀ᵐ z ∂ρ, z ∈ W)
    (hu : ∀ a, Regular S (U a)) (hv : ∀ b, Regular T (V b))
    (hd : ∀ a b, Regular (S ×ˢ T) (Function.uncurry (D a b)))
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ a b, Regular (S ×ˢ W) (Function.uncurry (K r a b))) ∧
      (∀ a b, Regular (S ×ˢ W) (Function.uncurry (L r a b))) ∧
      (∀ a b x, x ∈ S → ∀ z ∈ W, ‖K r a b x z - L r a b x z‖ ≤ δ r)) :
    Tendsto (fun r => exchange μ ν (insertLeg U (mixed ρ (K r))) V D -
      exchange μ ν (insertLeg U (mixed ρ (L r))) V D) (𝓝[>] 0) (𝓝 0) := by
  have htend := hδ.mul_const (2 * ρ.real univ)
  rw [zero_mul] at htend
  apply exchange_tendsto (F := fun r => mixed ρ (K r)) (A := fun r => mixed ρ (L r))
    hs ht hu hv hd htend
  filter_upwards [h] with r hr
  exact ⟨fun a => regular_mixed hw a (hr.1 a), fun a => regular_mixed hw a (hr.2.1 a),
    fun a _ hx => mixed_error hw a (hr.1 a) (hr.2.1 a) (hr.2.2 a) hx⟩

end QFT.InIn.Contour.TimeWindow
