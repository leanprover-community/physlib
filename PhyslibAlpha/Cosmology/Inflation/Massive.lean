/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Quadratic.OneMode
public import PhyslibAlpha.Cosmology.Inflation.BunchDavies

/-!
# A massive free scalar in de Sitter space

Obtain the normalized vacuum two-point function from the quadratic action.

## i. Overview

M denotes m²/H², and k is positive. The canonical incoming mode fixes an
irrelevant common phase by requiring q/(τ exp(−ikτ)) → H/√(2k). The physical
domain excludes τ = 0. Equal-time normalization follows by a conserved flux.

## ii. Key results

- `isBunchDavies_mode` constructs a mode at arbitrary real M.
- `canonical` proves the canonical relations.
- `unique` proves uniqueness on the negative half-line.

## iii. Table of contents

- A. Action and incoming data
- B. Constructing the solution
- C. Normalization and uniqueness

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex Filter Set QFT.Quadratic.OneMode
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive
open BunchDavies

/-!
## A. Action and incoming data
-/

/-- Square of the scale factor. -/
def weight (H t : ℝ) := 1 / (H^2 * t^2)

/-- Comoving frequency squared, M = m²/H². -/
def comovingFrequencySq (k M t : ℝ) := k^2 + M/t^2

/-- Asymptotic mode amplitude, in a fixed phase convention. -/
def scale (H k : ℝ) := H / Real.sqrt (2*k)

/-- Rotate out the plane wave and the asymptotic linear scale. -/
def rotate (k : ℝ) (q : ℝ → ℂ) (t : ℝ) := q t / t * conj (plane k t)

/-- Euler equation plus the two limits for the incoming vacuum. -/
structure IsBunchDavies (H k M : ℝ) (q v : ℝ → ℂ) : Prop where
  eq : ∀ t : ℝ, t < 0 → Solves (weight H) (comovingFrequencySq k M) q v t
  pos : Tendsto (rotate k q) atBot (𝓝 (scale H k : ℂ))
  vel : Tendsto (rotate k v) atBot (𝓝 (-(I * k) * scale H k))

variable {H k M t : ℝ}

lemma scale_sq (H : ℝ) (hk : 0 < k) : (scale H k : ℂ)^2 = H^2 / (2 * (k:ℂ)) := by
  rw [← ofReal_pow, scale, div_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

lemma equation_iff (hh : 0 < H) (k M : ℝ) (ht : t < 0) (q v : ℝ → ℂ) :
    Solves (weight H) (comovingFrequencySq k M) q v t ↔ HasDerivAt q (v t) t ∧
      HasDerivAt v (2 / (t:ℂ) * v t - ((k:ℂ)^2 + M / (t:ℂ)^2) * q t) t := by
  rw [QFT.Quadratic.OneMode.equation_iff]
  have hn := ofReal_ne_zero.mpr ht.ne
  have hH := ofReal_ne_zero.mpr hh.ne'
  have hd := (hasDerivAt_id' t).ofReal_comp
  have hw := ((hd.pow 2).const_mul ((H:ℂ)^2)).inv
    (mul_ne_zero (pow_ne_zero 2 hH) (pow_ne_zero 2 hn))
  simp only [weight, comovingFrequencySq, one_div, ofReal_add, ofReal_pow, ofReal_inv,
    ofReal_mul, ofReal_div, ofReal_one, Nat.cast_ofNat, Pi.pow_apply] at *
  apply and_congr_right
  intro _
  constructor
  · intro h
    have hu := ((hd.pow 2).const_mul ((H:ℂ)^2)).mul h
    apply (hu.congr_of_eventuallyEq ?_).congr_deriv
    · simp only [Pi.pow_apply]
      field_simp
      ring
    · filter_upwards [Iio_mem_nhds ht] with x hx
      have := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
      exact (mul_inv_cancel_left₀ (mul_ne_zero (pow_ne_zero 2 hH) (pow_ne_zero 2 this)) _).symm
  · intro h
    apply (hw.mul h).congr_deriv
    simp only [Pi.inv_apply]
    field_simp
    ring

/-!
## B. Constructing the solution
-/

/-- Field mode reconstructed from the incoming oscillator. -/
def mode (H k M t : ℝ) := (scale H k : ℂ) * (t * wave k M t)

/-- Velocity of the reconstructed field. -/
def velocity (H k M t : ℝ) := (scale H k : ℂ) * (wave k M t + t * waveDerivative k M t)

lemma isBunchDavies_mode (hh : 0 < H) (hk : 0 < k) (M : ℝ) :
    IsBunchDavies H k M (mode H k M) (velocity H k M) := by
  have h := incoming k M
  have hz : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_ofReal.tendsto _).comp (tendsto_inv_atBot_zero (𝕜 := ℝ))
  constructor
  · intro t ht
    rw [equation_iff hh k M ht]
    have hd := (hasDerivAt_id' t).ofReal_comp
    have he := equation hk M ht
    constructor
    · apply ((hd.mul he.1).const_mul (scale H k : ℂ)).congr_deriv
      simp [velocity]
    · apply ((he.1.add (hd.mul he.2)).const_mul (scale H k : ℂ)).congr_deriv
      have hn := ofReal_ne_zero.mpr ht.ne
      simp only [velocity, mode, ofReal_one]
      field_simp
      ring
  · have a := h.1.const_mul (scale H k : ℂ)
    rw [mul_one] at a
    apply a.congr'
    filter_upwards [eventually_lt_atBot 0] with t ht
    have hn := ofReal_ne_zero.mpr ht.ne
    unfold rotate mode
    field_simp
  · have b := ((h.1.mul hz).add h.2).const_mul (scale H k : ℂ)
    rw [mul_zero, zero_add, mul_comm (scale H k : ℂ)] at b
    apply b.congr'
    filter_upwards [eventually_lt_atBot 0] with t ht
    have hn := ofReal_ne_zero.mpr ht.ne
    unfold rotate velocity
    field_simp

/-!
## C. Normalization and uniqueness
-/

variable {q v r w : ℝ → ℂ}

lemma flux_eq (hh : 0 < H) (hk : 0 < k) (hq : IsBunchDavies H k M q v)
    (hr : IsBunchDavies H k M r w) (ht : t < 0) : flux (weight H) q v r w t = I := by
  have lim := ((hq.pos.mul hr.vel.star).sub (hq.vel.mul hr.pos.star)).const_mul
    (1 / (H:ℂ)^2)
  have hs : 1 / (H:ℂ)^2 * ((scale H k : ℂ) * star (-(I*k) * scale H k) -
      -(I*k) * scale H k * star (scale H k : ℂ)) = I := by
    simp only [star_def, map_neg, map_mul, conj_I, conj_ofReal]
    have hH := ofReal_ne_zero.mpr hh.ne'
    have hn := ofReal_ne_zero.mpr hk.ne'
    calc
      _ = 2 * I * k / (H:ℂ)^2 * (scale H k : ℂ)^2 := by ring
      _ = _ := by rw [scale_sq H hk]; field_simp
  rw [hs] at lim
  have hd : Tendsto (flux (weight H) q v r w) atBot (𝓝 I) := by
    refine lim.congr' ?_
    filter_upwards with x
    simp only [rotate, flux, weight, star_def, map_mul, map_div₀, conj_ofReal,
      starRingEnd_self_apply, ofReal_div, ofReal_mul, ofReal_one, ofReal_pow]
    rw [← one_mul ((1 / ((H:ℂ)^2 * (x:ℂ)^2)) * _), ← plane_mul_conj k x]
    ring
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hd
  filter_upwards [Iio_mem_atBot (0:ℝ)] with x hx
  exact conserved (convex_Iio 0) hq.eq hr.eq ht hx

lemma canonical (hh : 0 < H) (hk : 0 < k) (hq : IsBunchDavies H k M q v) (ht : t < 0) :
    QFT.Quadratic.Canonical (action (weight H) (comovingFrequencySq k M))
      (fun _ => lift q) (fun _ => lift v) t :=
  (canonical_iff _ _ _ _ _).mpr (flux_eq hh hk hq hq ht)

lemma unique (hh : 0 < H) (hk : 0 < k) (hq : IsBunchDavies H k M q v)
    (hr : IsBunchDavies H k M r w) (ht : t < 0) : q t = r t ∧ v t = w t := by
  have a := flux_eq hh hk hq hq ht
  have b := flux_eq hh hk hr hr ht
  have c := flux_eq hh hk hq hr ht
  have d := flux_eq hh hk hr hq ht
  let z := (weight H t : ℂ) * (q t * w t - v t * r t)
  have he : z * conj z = 0 := by
    calc
      _ = flux (weight H) q v q v t * flux (weight H) r w r w t -
          flux (weight H) q v r w t * flux (weight H) r w q v t := by
        simp only [z, flux, map_mul, map_sub, conj_ofReal]
        ring
      _ = 0 := by rw [a, b, c, d, sub_self]
  have hz : z = 0 := by simpa using he
  have h := c.trans b.symm
  have hn : flux (weight H) r w r w t ≠ 0 := b.symm ▸ I_ne_zero
  unfold flux at hn h
  unfold z at hz
  constructor
  · apply mul_right_cancel₀ hn
    linear_combination r t * h - conj (r t) * hz
  · apply mul_right_cancel₀ hn
    linear_combination w t * h - conj (w t) * hz

/-- Unequal-time vacuum contraction with the momentum delta function removed. -/
def greater (H k M x y : ℝ) := mode H k M x * conj (mode H k M y)

lemma two_point (hh : 0 < H) (hk : 0 < k) (hq : IsBunchDavies H k M q v)
    {x y : ℝ} (hx : x < 0) (hy : y < 0) : q x * conj (q y) = greater H k M x y := by
  rw [(unique hh hk hq (isBunchDavies_mode hh hk M) hx).1,
    (unique hh hk hq (isBunchDavies_mode hh hk M) hy).1]
  rfl

end Cosmology.Inflation.Massive
