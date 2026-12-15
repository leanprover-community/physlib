/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive
public import PhyslibAlpha.Mathematics.Analysis.AsymptoticDerivative

/-!
# Incoming field data for a free scalar in de Sitter space

## i. Overview

Subtract the incident plane wave from the rescaled field q(t)/t. The
residual tends to zero, and the mode equation forces its acceleration
to vanish as well. This determines the velocity for every real M = m²/H².

## ii. Key results

- `IsBunchDavies.of_field` constructs the vacuum data from the field limit.
- `unique_of_field` identifies both the field and its velocity.
- `two_point_of_field` identifies the greater Wightman function.

## iii. Table of contents

- A. Velocity at negative infinity
- B. Identification of the vacuum mode

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex Filter QFT.Quadratic.OneMode
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive
open BunchDavies

/-!
## A. Velocity at negative infinity
-/

variable {H k M : ℝ} {q v : ℝ → ℂ} (hh : 0 < H)
    (eq : ∀ t : ℝ, t < 0 → Solves (weight H) (comovingFrequencySq k M) q v t)
    (pos : Tendsto (rotate k q) atBot (𝓝 (scale H k : ℂ)))

include hh eq pos in
/-- The field limit and Euler equation determine the rotated velocity limit. -/
lemma velocity_of_field :
    Tendsto (rotate k v) atBot (𝓝 (-(I * k) * scale H k)) := by
  let C := (scale H k : ℂ)
  let f := fun t : ℝ => q t / t - C * plane k t
  let df := fun t : ℝ => v t / t - q t / (t:ℂ)^2 + I * k * C * plane k t
  let ddf := fun t : ℝ => -(k:ℂ)^2 * f t +
    (2 - (M:ℂ)) * (q t / t) * ((t:ℂ)⁻¹)^2
  have E := fun t ht => (equation_iff hh k M ht q v).mp (eq t ht)
  have d : ∀ᶠ t in atBot, HasDerivAt f (df t) t := by
    filter_upwards [eventually_lt_atBot 0] with t ht
    have hn := ofReal_ne_zero.mpr ht.ne
    apply (((E t ht).1.div (hasDerivAt_id' t).ofReal_comp hn).sub
      ((hasDerivAt_plane k t).const_mul C)).congr_deriv
    simp only [df, ofReal_one]
    field_simp
    ring
  have dd : ∀ᶠ t in atBot, HasDerivAt df (ddf t) t := by
    filter_upwards [eventually_lt_atBot 0] with t ht
    have hn := ofReal_ne_zero.mpr ht.ne
    have dt := (hasDerivAt_id' t).ofReal_comp
    apply ((((E t ht).2.div dt hn).sub
      ((E t ht).1.div (dt.pow 2) (pow_ne_zero 2 hn))).add
      ((hasDerivAt_plane k t).const_mul (I * k * C))).congr_deriv
    simp only [ddf, f, ofReal_one, Pi.pow_apply]
    field_simp
    ring_nf
    simp [I_sq]
  have inv : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal
  have hf : Tendsto f atBot (𝓝 0) := by
    have a := pos.sub_const (scale H k : ℂ)
    rw [sub_self] at a
    rw [tendsto_zero_iff_norm_tendsto_zero] at a ⊢
    apply a.congr'
    filter_upwards with t
    rw [← mul_one ‖f t‖, ← norm_plane k t, ← norm_conj (plane k t), ← norm_mul]
    simp [f, C, rotate, sub_mul, mul_assoc, plane_mul_conj]
  have hdd : Tendsto ddf atBot (𝓝 0) := by
    have a := pos.mul (inv.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at a
    have b : Tendsto (fun t : ℝ => q t / t * ((t:ℂ)⁻¹)^2) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at a ⊢
      simpa [rotate, norm_mul, norm_plane] using a
    simpa only [ddf, mul_zero, add_zero, mul_assoc] using
      (hf.const_mul (-(k:ℂ)^2)).add (b.const_mul (2 - (M:ℂ)))
  have hdf : Tendsto (fun t => df t * conj (plane k t)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul, norm_plane] using
      (AsymptoticDerivative.tendsto_zero_atBot d dd hf hdd).norm
  have a := (hdf.add (pos.mul inv)).sub_const (I * k * scale H k)
  simp only [mul_zero, add_zero, zero_sub] at a
  rw [neg_mul]
  apply a.congr'
  filter_upwards with t
  simp only [df, C, rotate, add_mul, sub_mul, mul_assoc, plane_mul_conj, mul_one]
  ring

/-!
## B. Identification of the vacuum mode
-/

include hh eq pos in
/-- Construct the full incoming data from the field asymptote alone
for a solution of the massive scalar equation. -/
lemma IsBunchDavies.of_field : IsBunchDavies H k M q v :=
  ⟨eq, pos, velocity_of_field hh eq pos⟩

/-- A positive-frequency solution with the prescribed amplitude agrees
with the canonical mode and its velocity throughout the physical domain. -/
lemma unique_of_field (hh : 0 < H) (hk : 0 < k)
    (eq : ∀ t : ℝ, t < 0 → Solves (weight H) (comovingFrequencySq k M) q v t)
    (pos : Tendsto (rotate k q) atBot (𝓝 (scale H k : ℂ))) {t : ℝ} (ht : t < 0) :
    q t = mode H k M t ∧ v t = velocity H k M t :=
  unique hh hk (IsBunchDavies.of_field hh eq pos) (isBunchDavies_mode hh hk M) ht

/-- The incoming field asymptote fixes the unequal-time vacuum contraction. -/
lemma two_point_of_field (hh : 0 < H) (hk : 0 < k)
    (eq : ∀ t : ℝ, t < 0 → Solves (weight H) (comovingFrequencySq k M) q v t)
    (pos : Tendsto (rotate k q) atBot (𝓝 (scale H k : ℂ))) {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    q x * conj (q y) = greater H k M x y :=
  two_point hh hk (IsBunchDavies.of_field hh eq pos) hx hy

end Cosmology.Inflation.Massive
