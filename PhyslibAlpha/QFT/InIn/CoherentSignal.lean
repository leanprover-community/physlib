/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.TreeChannel
public import PhyslibAlpha.QFT.InIn.BoundaryLimit

/-!
# Coherent power and interference

## i. Overview

Sum complex contributions to a common amplitude before taking its squared
modulus. The contributions may include branch phases and complex couplings.
An ordered pair of distinct labels contributes one real cross product.
Together the two orientations give twice its real part.

## ii. Key results

- `decompose` separates the diagonal powers from all interference terms.
- `order_power` applies this identity to integrated Wick channels.
- `error` propagates absolute amplitude errors, even at a zero of the signal.
- `boundary_error` uses the signed sums of the two endpoint coefficients.

## iii. Table of contents

- A. Interference
- B. Error bounds and limits

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/abs/1703.10166),
  Eqs. (74) and (96)–(100) for the signed branch amplitudes. [ref: chen2017]
-/

open Complex Filter MeasureTheory QFT.Wick
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace QFT.InIn.CoherentSignal

variable {κ : Type*} (s : Finset κ) (A : κ → ℂ)

/-!
## A. Interference
-/

/-- Power of a finite sum with all complex factors included in each term. -/
def power := normSq (∑ i ∈ s, A i)

/-- Off-diagonal part of the power, counting both orientations. -/
def interference [DecidableEq κ] :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, (A i * conj (A j)).re

/-- All terms refer to the same final state or vacuum oscillator. -/
lemma decompose [DecidableEq κ] :
    power s A = (∑ i ∈ s, normSq (A i)) + interference s A := by
  have h (z : ℂ) : normSq z = (z * conj z).re := by rw [mul_conj, ofReal_re]
  rw [power, h, map_sum, Finset.sum_mul, re_sum, interference, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, re_sum, h]
  exact (Finset.add_sum_erase _ (fun j => (A i * conj (A j)).re) hi).symm

/-- A common transfer factor can be restored after summing the diagrams. -/
lemma scale (z : ℂ) :
    power s (fun i => z * A i) = normSq z * power s A := by
  rw [power, ← Finset.mul_sum, normSq_mul, power]

/-- The same decomposition for any classification of the integrated graphs. -/
lemma order_power {α C ι X : Type} {n : ℕ} [Fintype C] [DecidableEq C] [Fintype ι]
    [MeasurableSpace X] (E : Expansion α) (ℓ : ℕ) (L : ι → Vertex α) (ext : List α)
    (label : Graph α n → C) (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ)
    (hi : ∀ a : Fin n → ι, ∀ b c, Integrable (fun x =>
      E.channel ℓ ext (L ∘ a) label c (K x) b (t x)) μ) :
    let M := fun c => E.channelOrder ℓ L ext Finset.univ label c K μ t
    normSq (E.order ℓ L ext K μ t) =
      (∑ c, normSq (M c)) + interference Finset.univ M := by
  intro M
  rw [E.order_eq_sum_channel ℓ L ext label K μ t hi]
  exact decompose Finset.univ M

/-!
## B. Error bounds and limits
-/

/-- Absolute error measured relative to the magnitude of the reference amplitude. -/
lemma amplitude_error {z w : ℂ} {δ : ℝ} (h : ‖z - w‖ ≤ δ) :
    |normSq z - normSq w| ≤ δ * (2 * ‖w‖ + δ) := by
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  rw [mul_comm (‖z‖ + ‖w‖)]
  apply mul_le_mul ((abs_norm_sub_norm_le z w).trans h) _ (by positivity)
    ((norm_nonneg _).trans h)
  linarith [norm_le_norm_sub_add z w]

/-- A per-diagram error budget gives a quadratic power error at exact cancellation. -/
lemma error (B : κ → ℂ) (ε : κ → ℝ) (h : ∀ i ∈ s, ‖A i - B i‖ ≤ ε i) :
    let δ := ∑ i ∈ s, ε i
    |power s A - power s B| ≤ δ * (2 * ‖∑ i ∈ s, B i‖ + δ) := by
  apply amplitude_error
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

/-- A common limit of the regulator preserves the coherent sum. -/
lemma tendsto {ι : Type*} {f : Filter ι} {M : ι → κ → ℂ}
    (h : ∀ k ∈ s, Tendsto (fun i => M i k) f (𝓝 (A k))) :
    Tendsto (fun i => power s (M i)) f (𝓝 (power s A)) :=
  (continuous_normSq.tendsto _).comp (tendsto_finsetSum _ h)

/-- Combine the boundary corrections coherently before estimating the power.
The branchwise corrections can be large even when both coefficient sums vanish. -/
lemma boundary_error {ι : Type*} {T : Set ℝ} {u du v dv : ℝ → ℂ}
    {G dG H dH : κ → ι → ℝ → ℂ} {L R : κ → ι → ℂ}
    (c : κ → ℂ) (he : ∀ k ∈ s, BoundaryLimit.Correction T u du v dv
      (G k) (dG k) (H k) (dH k) (L k) (R k)) (i : ι) {x : ℝ} (hx : x ∈ T) :
    let δ := ‖u x * (∑ k ∈ s, c k * L k i) + v x * (∑ k ∈ s, c k * R k i)‖
    |power s (fun k => c k * G k i x) - power s (fun k => c k * H k i x)| ≤
      δ * (2 * ‖∑ k ∈ s, c k * H k i x‖ + δ) := by
  apply amplitude_error
  exact le_of_eq (congrArg norm (BoundaryLimit.coherent s c he i x hx).1)

end QFT.InIn.CoherentSignal
