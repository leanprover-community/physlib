/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Perturbations.Curvature
public import PhyslibAlpha.Cosmology.Inflation.Massless

/-!
# Vacuum spectrum of the curvature perturbation

Compute the late-time power for a prescribed inverse-time pump.

## i. Overview

An inverse-time pump and constant positive sound speed identify the reduced
mode with a massless de Sitter mode at momentum ck. The two early-time limits
select the incoming state. The late-time power is independent of its phase.
Here H and ε are positive constants in the pump profile. This allows the
leading slow-roll approximation without imposing exact de Sitter evolution
on a background with nonzero Hubble slow-roll parameter.

## ii. Key results

- `inverse_time_iff` identifies the dynamics on the negative-time patch.
- `vacuum_power` derives the equal-time spectrum from the equation and incoming data.

## iii. Table of contents

- A. Inverse-time pump

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex Filter Set QFT.Quadratic QFT.Quadratic.OneMode
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Cosmology.Inflation.Perturbations.Curvature

/-!
## A. Inverse-time pump
-/

/-- Effective mode scale when a = −1/(Hτ) and z² = 2a² ε P/c².
P is the constant normalization of the prescribed pump. -/
def amplitude (H ε P c : ℝ) := H*c / Real.sqrt (2*ε*P)

lemma weight_amplitude {H ε P c t : ℝ} (he : 0 < ε) (hp : 0 < P) :
    Massive.weight (amplitude H ε P c) t = 2*ε*P / (H^2*t^2*c^2) := by
  rw [Massive.weight, amplitude, div_pow, Real.sq_sqrt (by positivity)]
  simp [div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm, mul_assoc]

lemma leading_power {H ε P c k : ℝ} (hh : 0 < H) (he : 0 < ε) (hp : 0 < P)
    (hc : 0 < c) (hk : 0 < k) :
    Tendsto (fun t => (k^3/(2*Real.pi^2) : ℝ) *
      Massless.boundary (amplitude H ε P c) (c*k) t) (𝓝[<] 0)
      (𝓝 ((H^2 / (8*Real.pi^2*ε*P*c) : ℝ) : ℂ)) := by
  have ha : 0 < amplitude H ε P c := by unfold amplitude; positivity
  have h := (Massless.power ha (mul_pos hc hk)).const_mul ((k^3/(2*Real.pi^2) : ℝ) : ℂ)
  convert h using 2
  rw [← ofReal_pow, amplitude, div_pow, Real.sq_sqrt (by positivity)]
  push_cast
  have hn := ofReal_ne_zero.mpr hk.ne'
  have hm := ofReal_ne_zero.mpr hc.ne'
  field_simp
  ring

/-- Identify the mode dynamics on the negative-time patch, independently
of how the pump is extended beyond the end of the patch. -/
lemma inverse_time_iff {H ε P c k t : ℝ} (he : 0 < ε) (hp : 0 < P)
    {z : ℝ → ℝ} {q v : ℝ → ℂ} (ht : t < 0)
    (hz : ∀ τ : ℝ, τ < 0 → z τ ^ 2 = 2*ε*P / (H^2*τ^2*c^2)) :
    Euler (reduced z (fun _ => c) k) (lift q) (lift v) t ↔
      Solves (Massive.weight (amplitude H ε P c)) (Massive.comovingFrequencySq (c*k) 0) q v t := by
  rw [euler_reduced_iff, equation_iff, Massive.comovingFrequencySq, zero_div, add_zero,
    weight_amplitude he hp, ← hz t ht]
  have hw : (fun x => (z x ^ 2 : ℝ) * v x) =ᶠ[𝓝 t]
      fun x => (Massive.weight (amplitude H ε P c) x : ℂ) * v x := by
    filter_upwards [gt_mem_nhds ht] with x hx
    rw [weight_amplitude he hp, hz x hx]
  exact and_congr_right fun _ => ⟨fun h => h.congr_of_eventuallyEq hw.symm,
    fun h => h.congr_of_eventuallyEq hw⟩

/-- Start with the reduced action and incoming data for a mode of frequency ck.
Only the negative conformal-time part of the pump enters. -/
lemma vacuum_power {H ε P c k : ℝ} (hh : 0 < H) (he : 0 < ε) (hp : 0 < P)
    (hc : 0 < c) (hk : 0 < k) {z : ℝ → ℝ} {q v : ℝ → ℂ}
    (hz : ∀ τ : ℝ, τ < 0 → z τ ^ 2 = 2*ε*P / (H^2*τ^2*c^2))
    (eq : ∀ τ : ℝ, τ < 0 → Euler (reduced z (fun _ => c) k) (lift q) (lift v) τ)
    (pos : Tendsto (Massive.rotate (c*k) q) atBot
      (𝓝 (Massive.scale (amplitude H ε P c) (c*k) : ℂ)))
    (vel : Tendsto (Massive.rotate (c*k) v) atBot
      (𝓝 (-(I * (c*k:ℝ)) * Massive.scale (amplitude H ε P c) (c*k)))) :
    Tendsto (fun τ => (k^3/(2*Real.pi^2) : ℝ) * (q τ * conj (q τ))) (𝓝[<] (0:ℝ))
      (𝓝 ((H^2 / (8*Real.pi^2*ε*P*c) : ℝ) : ℂ)) := by
  have ha : 0 < amplitude H ε P c := by unfold amplitude; positivity
  have hq : Massive.IsBunchDavies (amplitude H ε P c) (c*k) 0 q v :=
    ⟨fun t ht => (inverse_time_iff he hp ht hz).mp (eq t ht), pos, vel⟩
  have h := tendsto_nhds_unique
    ((Massless.power ha (mul_pos hc hk)).const_mul ((k^3/(2*Real.pi^2) : ℝ) : ℂ))
    (leading_power hh he hp hc hk)
  rw [← h]
  exact (Massless.diagonal_power ha (mul_pos hc hk) hq).const_mul _

end Cosmology.Inflation.Perturbations.Curvature
