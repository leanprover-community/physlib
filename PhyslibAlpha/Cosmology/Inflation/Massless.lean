/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive

/-!
# Massless de Sitter boundary contraction

Recover the elementary massless expression from the incoming solution.

## i. Overview

Only negative times enter the equation. The right endpoint of the two-point
function is the left limit of its second time argument. The field extends
continuously there even though the kinetic weight diverges.

## ii. Key results

- `isBunchDavies_field` verifies the candidate mode and the incoming data.
- `boundary_eq` evaluates the late-time leg.
- `hasDerivAt_boundary` differentiates the leg at the interaction time.
- `power` gives the late-time two-point amplitude.

## iii. Table of contents

- A. Exact solution
- B. Boundary contraction

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex Set Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massless
open BunchDavies Massive

/-!
## A. Exact solution
-/

/-- Elementary solution with the same phase as the incoming construction. -/
def field (H k t : ℝ) := (scale H k : ℂ) * ((t:ℂ) - I/k) * plane k t

/-- Conformal time derivative of the massless field mode. -/
def fieldDerivative (H k t : ℝ) := (scale H k : ℂ) * (-(I * k) * t) * plane k t

variable {H k t : ℝ}

/-- The massless equation in conformal time, before imposing incoming conditions. -/
lemma field_equation (H : ℝ) (hk : 0 < k) {x : ℝ} (hx : x < 0) :
    HasDerivAt (field H k) (fieldDerivative H k x) x ∧
    HasDerivAt (fieldDerivative H k)
      (2 / (x : ℂ) * fieldDerivative H k x - (k : ℂ)^2 * field H k x) x := by
  have hn := ofReal_ne_zero.mpr hk.ne'
  have hd := (hasDerivAt_id' x).ofReal_comp
  have ht := ofReal_ne_zero.mpr hx.ne
  have du := ((hd.sub_const (I / k)).const_mul (scale H k : ℂ)).mul (hasDerivAt_plane k x)
  have dv := ((hd.const_mul (-(I * k))).const_mul (scale H k : ℂ)).mul (hasDerivAt_plane k x)
  unfold field fieldDerivative
  refine ⟨du.congr_deriv ?_, dv.congr_deriv ?_⟩ <;>
    simp only [ofReal_one] <;> field_simp <;> ring_nf <;> simp [I_sq] <;> ring

lemma isBunchDavies_field (hh : 0 < H) (hk : 0 < k) :
    IsBunchDavies H k 0 (field H k) (fieldDerivative H k) := by
  have hn := ofReal_ne_zero.mpr hk.ne'
  constructor
  · intro x hx
    rw [Massive.equation_iff hh k 0 hx]
    simpa only [ofReal_zero, zero_div, add_zero] using field_equation H hk hx
  · have hz : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atBot (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuous_ofReal.tendsto _).comp (tendsto_inv_atBot_zero (𝕜 := ℝ))
    have h := (hz.const_mul (I/k)).const_sub 1 |>.const_mul (scale H k : ℂ)
    rw [mul_zero, sub_zero, mul_one] at h
    apply h.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    have ht := ofReal_ne_zero.mpr hx.ne
    unfold rotate field
    rw [← mul_one ((scale H k : ℂ) * (1 - _))]
    conv => lhs; rhs; rw [← plane_mul_conj k x]
    field_simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    have ht := ofReal_ne_zero.mpr hx.ne
    unfold rotate fieldDerivative
    rw [← mul_one (-(I * k) * (scale H k : ℂ)), ← plane_mul_conj k x]
    field_simp

lemma mode_eq (hh : 0 < H) (hk : 0 < k) (ht : t < 0) : mode H k 0 t = field H k t :=
  (Massive.unique hh hk (isBunchDavies_mode hh hk 0) (isBunchDavies_field hh hk) ht).1

/-!
## B. Boundary contraction
-/

/-- The observable obtained from the incoming solution by a one-sided limit. -/
def boundary (H k t : ℝ) := limUnder (𝓝[<] (0:ℝ)) (greater H k 0 t)

lemma continuous_field (H k : ℝ) : Continuous (field H k) := by
  have := continuous_plane k
  unfold field
  fun_prop

lemma boundary_limit (hh : 0 < H) (hk : 0 < k) (ht : t < 0) :
    Tendsto (greater H k 0 t) (𝓝[<] 0) (𝓝 (field H k t * conj (field H k 0))) := by
  have hc := continuous_field H k
  apply (((hc.continuousWithinAt (x := 0) (s := Iio 0)).tendsto.star.const_mul
    (field H k t))).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [greater, mode_eq hh hk ht, mode_eq hh hk hx]
  rfl

lemma boundary_eq (hh : 0 < H) (hk : 0 < k) (ht : t < 0) :
    boundary H k t = H^2 * (1 + I * k * t) * plane k t / (2 * (k:ℂ)^3) := by
  rw [boundary, (boundary_limit hh hk ht).limUnder_eq]
  have hn := ofReal_ne_zero.mpr hk.ne'
  simp only [field, show plane k 0 = 1 by simp [plane], mul_one, ofReal_zero, zero_sub,
    map_mul, map_neg, map_div₀, conj_ofReal, conj_I]
  calc
    _ = (scale H k : ℂ)^2 * (1 + I * k * t) * plane k t / k^2 := by
      field_simp
      ring_nf
      simp [I_sq]
    _ = _ := by rw [scale_sq H hk]; field_simp

/-- Conformal time derivative of the greater contraction at the bulk endpoint.
The observation time has already been taken to zero from below. -/
lemma hasDerivAt_boundary (hh : 0 < H) (hk : 0 < k) (ht : t < 0) :
    HasDerivAt (boundary H k) ((H : ℂ)^2 * t * plane k t / (2 * k)) t := by
  have hd := (hasDerivAt_id' t).ofReal_comp
  have h := ((((hd.const_mul (I * k)).const_add 1).const_mul ((H : ℂ)^2)).mul
    (hasDerivAt_plane k t)).div_const (2 * (k : ℂ)^3)
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · have : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    simp only [ofReal_one]
    field_simp
    ring_nf
    simp [I_sq]
  · filter_upwards [Iio_mem_nhds ht] with x hx
    exact boundary_eq hh hk hx

lemma power (hh : 0 < H) (hk : 0 < k) :
    Tendsto (boundary H k) (𝓝[<] 0) (𝓝 (H^2 / (2 * (k:ℂ)^3))) := by
  let f := fun t : ℝ => (H:ℂ)^2 * (1 + I * k * t) * plane k t / (2 * (k:ℂ)^3)
  have := continuous_plane k
  have hc : Continuous f := by unfold f; fun_prop
  have h := (hc.continuousWithinAt (x := 0) (s := Iio 0)).tendsto
  rw [show f 0 = _ from (by simp [f, plane] : f 0 = H^2 / (2 * (k:ℂ)^3))] at h
  exact h.congr' (eventually_of_mem self_mem_nhdsWithin fun _ ht => (boundary_eq hh hk ht).symm)

/-- Exact finite-time correction to the late-time power for a massless mode. -/
lemma equal_time {q v : ℝ → ℂ} (hh : 0 < H) (hk : 0 < k) (hq : IsBunchDavies H k 0 q v)
    (ht : t < 0) : ‖q t‖^2 = H^2 / (2*k^3) * (1 + (k*t)^2) := by
  rw [(Massive.unique hh hk hq (isBunchDavies_field hh hk) ht).1, field,
    norm_mul, norm_plane, mul_one, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
    scale, div_pow, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  ring

/-- Equal-time power and the iterated boundary limit agree for every solution
with the normalized incoming data. -/
lemma diagonal_power {q v : ℝ → ℂ} (hh : 0 < H) (hk : 0 < k) (hq : IsBunchDavies H k 0 q v) :
    Tendsto (fun x => q x * conj (q x)) (𝓝[<] (0:ℝ)) (𝓝 (H^2 / (2 * (k:ℂ)^3))) := by
  have hc := continuous_field H k
  have h := (hc.continuousWithinAt (x := 0) (s := Iio 0)).tendsto
  have hb : Tendsto (boundary H k) (𝓝[<] (0:ℝ)) (𝓝 (field H k 0 * conj (field H k 0))) := by
    apply (h.mul_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (boundary_limit hh hk hx).limUnder_eq.symm
  rw [tendsto_nhds_unique (power hh hk) hb]
  apply (h.mul h.star).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(Massive.unique hh hk hq (isBunchDavies_field hh hk) hx).1]
  rfl

end Cosmology.Inflation.Massless
