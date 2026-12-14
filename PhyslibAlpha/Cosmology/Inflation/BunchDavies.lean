/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.BoundedEvolution
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Tactic.LinearCombination

/-!
# Incoming modes for the inverse-square potential

Construct the Bunch–Davies solution for arbitrary real mass squared.

## i. Overview

Use the time coordinate s = −1/τ. In a plane-wave basis the coefficient
matrix is bounded even at the past endpoint. A convergent series constructs
the mode and its derivative, without assuming any Hankel identities.

## ii. Key results

- `incoming` gives the two incoming boundary conditions.
- `equation` verifies both derivatives at every negative conformal time.

## iii. Table of contents

- A. The amplitude system
- B. Reconstruction and the past boundary
- C. Mode equation

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex Filter Set BoundedEvolution
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.BunchDavies

/-!
## A. The amplitude system
-/

/-- Positive-frequency plane wave in conformal time. -/
def plane (k t : ℝ) := exp (-(I * k) * t)

lemma norm_plane (k t : ℝ) : ‖plane k t‖ = 1 := by simp [plane, norm_exp, mul_re]

lemma plane_mul_conj (k t : ℝ) : plane k t * conj (plane k t) = 1 := by
  rw [mul_conj', norm_plane]; simp

lemma hasDerivAt_plane (k t : ℝ) : HasDerivAt (plane k) (-(I * k) * plane k t) t := by
  apply (((hasDerivAt_id' t).ofReal_comp.const_mul (-(I * k))).cexp).congr_deriv
  simp [plane, mul_comm]

lemma continuous_plane (k : ℝ) : Continuous (plane k) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_plane k t).continuousAt

/-- Strength in the plane wave basis, with M = m²/H². -/
def coupling (k M : ℝ) := (2 - (M:ℂ)) / (2 * I * k)

/-- Generator in the two-dimensional interaction picture. -/
def matrix (e c : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  let f := e • ContinuousLinearMap.fst ℝ ℂ ℂ + conj e • ContinuousLinearMap.snd ℝ ℂ ℂ
  ((-c * conj e) • f).prod ((c * e) • f)

lemma matrix_apply (e c : ℂ) (v : ℂ × ℂ) :
    matrix e c v = (-c * conj e * (e * v.1 + conj e * v.2),
      c * e * (e * v.1 + conj e * v.2)) := rfl

/-- Bounded plane-wave mixing evolution with past endpoint s = 0. -/
def system (k M : ℝ) : System (ℂ × ℂ) where
  A := fun s => matrix (plane k (-s⁻¹)) (coupling k M)
  C := ‖coupling k M‖ * 2
  pos := by positivity
  bound := by
    intro s _ v
    rw [matrix_apply, Prod.norm_def]
    simp only [norm_mul, norm_neg, norm_conj, norm_plane, one_mul, max_self, Prod.norm_def,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_conj, norm_plane, one_mul, one_mul, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  cont := by
    intro f hf
    simp only [matrix_apply, plane]
    fun_prop (disch := intro x hx; exact (mem_Ioi.mp hx).ne')

/-!
## B. Reconstruction and the past boundary
-/

/-- Plane-wave coefficients at conformal time τ. -/
def amplitudes (k M t : ℝ) := solution (system k M) (1,0) (-t⁻¹)

/-- Incoming unit-amplitude solution of the canonical oscillator equation. -/
def wave (k M t : ℝ) :=
  plane k t * (amplitudes k M t).1 + conj (plane k t) * (amplitudes k M t).2

/-- Conformal-time derivative of `wave` in the same plane-wave basis. -/
def waveDerivative (k M t : ℝ) :=
  -(I * k) * (plane k t * (amplitudes k M t).1 - conj (plane k t) * (amplitudes k M t).2)

lemma tendsto_amplitudes_atBot (k M : ℝ) : Tendsto (amplitudes k M) atBot (𝓝 (1,0)) := by
  refine (initial (system k M) (1,0)).comp (f := fun t : ℝ => -t⁻¹) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
    (tendsto_inv_atBot_zero (𝕜 := ℝ)).neg, ?_⟩
  filter_upwards [eventually_lt_atBot 0] with t ht
  exact neg_pos.mpr (inv_lt_zero.mpr ht)

lemma incoming (k M : ℝ) :
    Tendsto (fun t => wave k M t * conj (plane k t)) atBot (𝓝 1) ∧
    Tendsto (fun t => waveDerivative k M t * conj (plane k t)) atBot (𝓝 (-(I * k))) := by
  have h := tendsto_amplitudes_atBot k M
  have b : Tendsto (fun t => conj (plane k t) * conj (plane k t) * (amplitudes k M t).2)
      atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul, norm_plane] using ((continuous_snd.tendsto _).comp h).norm
  have a : Tendsto (fun t => plane k t * conj (plane k t) * (amplitudes k M t).1)
      atBot (𝓝 1) := by
    simpa [plane_mul_conj, Function.comp_def] using (continuous_fst.tendsto _).comp h
  constructor
  · convert (a.add b) using 1
    · ext t : 1
      unfold wave
      ring
    · simp
  · convert ((a.sub b).const_mul (-(I * k))) using 1
    · ext t : 1
      unfold waveDerivative
      ring
    · simp

/-!
## C. Mode equation
-/

lemma hasDerivAt_amplitudes (k M : ℝ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun x => (amplitudes k M x).1)
      ((t:ℂ)⁻¹^2 * (-coupling k M * conj (plane k t) * wave k M t)) t ∧
    HasDerivAt (fun x => (amplitudes k M x).2)
      ((t:ℂ)⁻¹^2 * (coupling k M * plane k t * wave k M t)) t := by
  have hs : HasDerivAt (fun x : ℝ => -x⁻¹) (t⁻¹^2) t := by
    apply ((hasDerivAt_id' t).inv ht.ne).neg.congr_deriv
    ring
  have hd := (evolves (system k M) (1,0) (neg_pos.mpr (inv_lt_zero.mpr ht))).scomp t hs
  have eq : (system k M).A (-t⁻¹) = matrix (plane k t) (coupling k M) := by simp [system]
  rw [eq, matrix_apply] at hd
  have h₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd
  have h₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd
  have scale (z : ℂ) : t⁻¹^2 • z = (t : ℂ)⁻¹^2 * z := by
    rw [real_smul, ofReal_pow, ofReal_inv]
  exact ⟨h₁.congr_deriv (scale _), h₂.congr_deriv (scale _)⟩

lemma equation {k t : ℝ} (hk : 0 < k) (M : ℝ) (ht : t < 0) :
    HasDerivAt (wave k M) (waveDerivative k M t) t ∧
    HasDerivAt (waveDerivative k M) (((2 - M) / (t:ℂ)^2 - k^2) * wave k M t) t := by
  have h := hasDerivAt_amplitudes k M ht
  have d := hasDerivAt_plane k t
  have dc : HasDerivAt (fun x => conj (plane k x)) (I * k * conj (plane k t)) t := by
    simpa [star_def] using d.star
  constructor
  · apply ((d.mul h.1).add (dc.mul h.2)).congr_deriv
    unfold waveDerivative
    ring
  · apply (((d.mul h.1).sub (dc.mul h.2)).const_mul (-(I*k))).congr_deriv
    have hc : 2 * I * k * coupling k M = 2 - (M:ℂ) :=
      mul_div_cancel₀ _ (by simp [hk.ne'])
    have hp : (I * k)^2 = -(k:ℂ)^2 := by rw [mul_pow, I_sq, neg_one_mul]
    have e : 2 * I * k * coupling k M * (plane k t * conj (plane k t)) = 2 - (M:ℂ) := by
      rw [plane_mul_conj, mul_one, hc]
    unfold wave
    linear_combination
      (plane k t * (amplitudes k M t).1 + conj (plane k t) * (amplitudes k M t).2) * hp +
      ((plane k t * (amplitudes k M t).1 + conj (plane k t) * (amplitudes k M t).2) / (t:ℂ)^2) * e

end Cosmology.Inflation.BunchDavies
