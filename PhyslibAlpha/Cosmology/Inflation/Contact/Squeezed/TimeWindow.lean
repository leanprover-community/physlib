/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Contact.Squeezed.Basic

/-!
# Squeezed limit on a finite time window

Deduce a bispectrum error estimate from a local bound on the soft leg.

## i. Overview

At fixed positive cutoffs a ≤ x ≤ b, small enough c ensures that every
soft argument cx lies in the domain of the local expansion. Compactness supplies
all three absolute convergence statements and a common integrated error constant.
The constant may depend on both cutoffs.

## ii. Key results

- `window_moments` proves existence of the hard moments.
- `bispectrum_error_window` gives an explicit bound at each admissible momentum ratio.
- `bispectrum_isBigO` takes a local O(z²) hypothesis to an O(1/c) error.

## iii. Table of contents

- A. Compact support
- B. Squeezed asymptotics

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S4.SS1),
  Eqs. (46)–(52). [ref: wang2026]
-/

open Complex MeasureTheory Filter Set Asymptotics
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Squeezed

/-!
## A. Compact support
-/

/-- A sharp time window in the dimensionless variable x = −kτ. -/
def window (a b : ℝ) : ℝ → ℂ := (Icc a b).indicator (fun _ => 1)

variable {a b ρ : ℝ} {T : ℝ → ℂ}

lemma hard_window (T : ℝ → ℂ) (a b : ℝ) (x : ℝ) :
    hard T (window a b) x = (Icc a b).indicator (fun y => (y : ℂ)⁻¹ ^ 4 * T y ^ 2) x := by
  by_cases hx : x ∈ Icc a b <;> simp [hard, window, hx]

lemma continuousOn_hard (ht : ContinuousOn T (Ioi 0)) :
    ContinuousOn (fun y : ℝ => (y : ℂ)⁻¹ ^ 4 * T y ^ 2) (Ioi 0) := by
  have h := continuous_ofReal.continuousOn (s := Ioi 0)
  exact ((h.inv₀ (fun _ hx => ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne')).pow 4).mul (ht.pow 2)

lemma window_integrable (ha : 0 < a) (ht : ContinuousOn T (Ioi 0))
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) :
    IntegrableOn (fun x => hard T (window a b) x * f x) (Ioi 0) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have e : (fun x => hard T (window a b) x * f x) = (Icc a b).indicator
      (fun x => (x : ℂ)⁻¹ ^ 4 * T x ^ 2 * f x) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [hard_window, hx]
  rw [e]
  exact ((integrable_indicator_iff (μ := volume) measurableSet_Icc).mpr
    (((continuousOn_hard ht).mul hf).mono hsub).integrableOn_Icc).integrableOn

/-- Both Mellin moments exist at fixed cutoffs. -/
lemma window_moments (ha : 0 < a) (ht : ContinuousOn T (Ioi 0)) (b ρ : ℝ) :
    Moments (hard T (window a b)) ρ :=
  ⟨window_integrable ha ht (continuousOn_branch ρ),
   window_integrable ha ht (continuousOn_branch ρ).star⟩

/-!
## B. Squeezed asymptotics
-/

/-- Common integrated weight for an error bounded by B times the squared soft argument. -/
def weight (T : ℝ → ℂ) (a b B : ℝ) (x : ℝ) :=
  ‖hard T (window a b) x‖ * (B * x^2)

lemma weight_integrable (ha : 0 < a) (ht : ContinuousOn T (Ioi 0)) (b B : ℝ) :
    IntegrableOn (weight T a b B) (Ioi 0) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have e : weight T a b B = (Icc a b).indicator
      (fun x => ‖(x : ℂ)⁻¹ ^ 4 * T x ^ 2‖ * (B * x^2)) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [weight, hard_window, hx]
  rw [e]
  have h := (continuousOn_hard ht).norm.mul
    (continuousOn_const (c := B) |>.mul ((continuousOn_id' (Ioi 0)).pow 2))
  exact ((integrable_indicator_iff (μ := volume) measurableSet_Icc).mpr
    (h.mono hsub).integrableOn_Icc).integrableOn

/-- A local error bound valid for 0 < z < δ controls every ratio c with c b < δ.
The integral on the right is independent of the momentum ratio. -/
lemma bispectrum_error_window {H k c δ B : ℝ} (hH : 0 < H) (hk : 0 < k) (ha : 0 < a)
    (hc : 0 < c) (hcb : c * b < δ) (g : ℝ) (ht : ContinuousOn T (Ioi 0)) {C : ℂ}
    (small : ∀ ⦃z : ℝ⦄, z ∈ Ioo 0 δ → ‖T z - soft ρ C z‖ ≤ B * ‖z^2‖) :
    let W := window a b
    let A := -2 * g * H^2 / k^6
    |(Contact.bispectrum H k c g T W).re -
      A / c ^ (3 / 2 : ℝ) * oscillation ρ c (C * moment (hard T W) ρ)| ≤
      |A| / c * ∫ x in Ioi 0, weight T a b B x := by
  intro W A
  have ht' : ContinuousOn (fun x => T (c * x)) (Ioi 0) :=
    ht.comp (continuousOn_const.mul continuousOn_id) (fun _ hx => mul_pos hc hx)
  have e : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ‖hard T W x‖ * ‖T (c * x) - soft ρ C (c * x)‖ ≤ c^2 * weight T a b B x := by
    filter_upwards with x
    by_cases hx : x ∈ Icc a b
    · have hy : c * x ∈ Ioo 0 δ := ⟨mul_pos hc (ha.trans_le hx.1),
        (mul_le_mul_of_nonneg_left hx.2 hc.le).trans_lt hcb⟩
      have he : ‖T (c * x) - soft ρ C (c * x)‖ ≤ B * ‖(c * x)^2‖ := small hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
      apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
      unfold weight W
      exact le_of_eq (by ring)
    · simp [W, weight, hard_window, hx]
  exact bispectrum_error hH hk hc g T W C _ (window_moments ha ht b ρ)
    (window_integrable ha ht ht') (weight_integrable ha ht b B) e

/-- For a continuous transfer profile with a local O(z²) remainder, the regulated
in-in integral differs from its oscillatory template by O(1/c) as c → 0⁺. -/
lemma bispectrum_isBigO {H k : ℝ} (hH : 0 < H) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b)
    (g : ℝ) (ht : ContinuousOn T (Ioi 0)) {C : ℂ}
    (hs : (fun z => T z - soft ρ C z) =O[𝓝[>] 0] fun z => z^2) :
    let W := window a b
    let A := -2 * g * H^2 / k^6
    (fun c => (Contact.bispectrum H k c g T W).re -
      A / c ^ (3 / 2 : ℝ) * oscillation ρ c (C * moment (hard T W) ρ)) =O[𝓝[>] 0]
      fun c : ℝ => c⁻¹ := by
  intro W A
  obtain ⟨B, _, hB⟩ := hs.exists_pos
  obtain ⟨δ, hδ, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hB.bound
  have hb := ha.trans_le hab
  apply IsBigO.of_bound (|A| * ∫ x in Ioi 0, weight T a b B x)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hb)] with c hc
  have hc' : 0 < c := hc.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc')]
  apply (bispectrum_error_window hH hk ha hc' ((lt_div_iff₀ hb).mp hc.2) g ht
    (C := C) (ρ := ρ) (B := B) (fun _ hz => small hz)).trans
  exact le_of_eq (by ring)

end Cosmology.Inflation.Squeezed
