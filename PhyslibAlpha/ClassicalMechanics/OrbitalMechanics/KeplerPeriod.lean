/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.KeplerEllipse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Kepler's third law
The least positive period of collision-free bound motion under inverse-square gravity.

## i. Overview

Write `E` for the specific energy, `μ` for the gravitational parameter and `k = √(-2 E)`.
The eccentric anomaly up to an additive constant is `k (k² t + ⟪x,v⟫) / μ`. Its derivative
is `k / ‖x‖`, so it advances even on the slowest part of the orbit. In this variable the
displacement from the ellipse center and a scaled velocity form a harmonic oscillator.

## ii. Key results

- `IsBoundOrbit.hasDerivAt_eccentricPhase` gives the angular rate in eccentric anomaly.
- `IsBoundOrbit.exists_full_turn` guarantees that the phase advances by a full turn.
- `IsBoundOrbit.period_law` relates the shortest positive period to the semi-major axis.

## iii. Table of contents

- A. The eccentric anomaly
- B. A full turn in finite time
- C. Harmonic motion in eccentric anomaly
- D. The least positive period

## iv. References

* Goldstein, Poole and Safko, Classical Mechanics, 3rd ed., Chapter 3.
  [ref: goldstein_classicalmechanics]
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace
open Set

namespace ClassicalMechanics.Kepler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-!
## A. The eccentric anomaly
-/

/-- An all-time solution of the Kepler equation with negative initial specific energy. -/
structure IsBoundOrbit (μ : ℝ) (x v : ℝ → V) : Prop where
  /-- The gravitational parameter is positive. -/
  mu_pos : 0 < μ
  /-- The trajectory never hits the center of force. -/
  ne_zero : ∀ t, x t ≠ 0
  /-- The velocity is the derivative of the position. -/
  velocity : ∀ t, HasDerivAt x (v t) t
  /-- The acceleration is due to inverse-square gravity. -/
  gravity : ∀ t, HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t
  /-- The initial energy per unit mass is negative. -/
  bound : specificEnergy μ (x 0) (v 0) < 0

/-- Eccentric anomaly up to a constant, with `k² = -2 E`. The origin of time need not be
at periapsis. -/
def eccentricPhase (μ k : ℝ) (x v : ℝ → V) (t : ℝ) : ℝ :=
  k * (k ^ 2 * t + ⟪x t, v t⟫) / μ

namespace IsBoundOrbit

variable {μ k : ℝ} {x v : ℝ → V} (h : IsBoundOrbit μ x v)

include h

/-- The energy balance expressed in terms of the speed scale `k`. -/
lemma speed_sq (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0)) (t : ℝ) :
    ‖v t‖ ^ 2 = 2 * μ / ‖x t‖ - k ^ 2 := by
  have hd (u : ℝ) := hasDerivAt_specificEnergy (h.velocity u) (h.gravity u) (h.ne_zero u)
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  rw [hk, ← he, specificEnergy]
  ring

/-- The eccentric anomaly advances at a rate inversely proportional to the radius. -/
lemma hasDerivAt_eccentricPhase (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0)) (t : ℝ) :
    HasDerivAt (eccentricPhase μ k x v) (k / ‖x t‖) t := by
  have hn := norm_ne_zero_iff.mpr (h.ne_zero t)
  have hμ := h.mu_pos
  have hd := ((hasDerivAt_id' t).const_mul (k ^ 2)).add ((h.velocity t).inner ℝ (h.gravity t))
  convert! (hd.const_mul k).div_const μ using 1
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    h.speed_sq hk]
  field_simp
  ring

/-!
## B. A full turn in finite time
-/

/-- The squared speed is nonnegative, so the phase rate is at least half the mean motion. -/
lemma phase_rate_lower_bound (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0))
    (hk₀ : 0 < k) (t : ℝ) : k ^ 3 / (2 * μ) ≤ k / ‖x t‖ := by
  have hμ := h.mu_pos
  have hn := norm_pos_iff.mpr (h.ne_zero t)
  have hv := sq_nonneg ‖v t‖
  rw [h.speed_sq hk] at hv
  have hle := (le_div_iff₀ hn).mp (sub_nonneg.mp hv)
  field_simp
  linarith

/-- From any starting time the eccentric anomaly eventually advances by exactly one turn. -/
lemma exists_full_turn (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0))
    (hk₀ : 0 < k) (s : ℝ) :
    ∃ t, eccentricPhase μ k x v t - eccentricPhase μ k x v s = 2 * Real.pi := by
  let f := eccentricPhase μ k x v
  let c := k ^ 3 / (2 * μ)
  have hμ := h.mu_pos
  have hc : 0 < c := by unfold c; positivity
  let b := s + 2 * Real.pi / c
  have hb : s < b := lt_add_of_pos_right _ (by positivity)
  have hf : Continuous f := continuous_iff_continuousAt.2 fun u =>
    (h.hasDerivAt_eccentricPhase hk u).continuousAt
  obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope f (fun t => k / ‖x t‖) hb
    hf.continuousOn (fun t _ => h.hasDerivAt_eccentricPhase hk t)
  have hle : c ≤ (f b - f s) / (b - s) := hu ▸ h.phase_rate_lower_bound hk hk₀ u
  have step := (le_div_iff₀ (sub_pos.mpr hb)).mp hle
  rw [show b - s = 2 * Real.pi / c by unfold b; ring, mul_div_cancel₀ _ hc.ne'] at step
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hb.le hf.continuousOn
    (show f s + 2 * Real.pi ∈ Icc (f s) (f b) from
      ⟨le_add_of_nonneg_right (by positivity), by linarith⟩)
  exact ⟨t, sub_eq_iff_eq_add'.mpr ht⟩

/-!
## C. Harmonic motion in eccentric anomaly
-/

omit h in
private lemma rotated_eq {q p : ℝ → V} {f g : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (g u) u)
    (hq : ∀ u, HasDerivAt q (g u • p u) u)
    (hp : ∀ u, HasDerivAt p (-(g u) • q u) u) (s t : ℝ) :
    Real.cos (f t - f s) • q t - Real.sin (f t - f s) • p t = q s := by
  let z := fun u => Real.cos (f u - f s) • q u - Real.sin (f u - f s) • p u
  have hd (u : ℝ) : HasDerivAt z 0 u := by
    have ha := (hf u).sub_const (f s)
    convert! (ha.cos.smul (hq u)).sub (ha.sin.smul (hp u)) using 1
    module
  have hz := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t s
  simpa [z] using hz

/-- Scaled displacement from the center of the ellipse. The vector from the force center
to the second focus is the initial Runge-Lenz vector divided by the specific energy. -/
def centered (μ k : ℝ) (x v : ℝ → V) (t : ℝ) : V :=
  k ^ 2 • x t + rungeLenz μ (x 0) (v 0)

/-- Derivative of the scaled displacement with respect to eccentric anomaly. -/
def tangent (k : ℝ) (x v : ℝ → V) (t : ℝ) : V := (k * ‖x t‖) • v t

lemma hasDerivAt_centered (k t : ℝ) :
    HasDerivAt (centered μ k x v) ((k / ‖x t‖) • tangent k x v t) t := by
  have hn := norm_ne_zero_iff.mpr (h.ne_zero t)
  convert! ((h.velocity t).const_smul (k ^ 2)).add_const (rungeLenz μ (x 0) (v 0)) using 1
  rw [tangent, smul_smul]
  congr 1
  field_simp

lemma hasDerivAt_tangent (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0)) (t : ℝ) :
    HasDerivAt (tangent k x v) (-(k / ‖x t‖) • centered μ k x v t) t := by
  have hn := norm_ne_zero_iff.mpr (h.ne_zero t)
  have hr := (h.velocity t).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  have hd (u : ℝ) := hasDerivAt_rungeLenz (h.velocity u) (h.gravity u) (h.ne_zero u)
  have hA := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  convert! (hr.const_mul k).smul (h.gravity t) using 1
  rw [centered, ← hA, rungeLenz, h.speed_sq hk]
  match_scalars <;> field_simp
  ring

/-- The scaled position and tangent rotate through the difference of eccentric anomalies. -/
lemma rotation (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0)) (s t : ℝ) :
    let δ := eccentricPhase μ k x v t - eccentricPhase μ k x v s
    let q := centered μ k x v
    let p := tangent k x v
    Real.cos δ • q t - Real.sin δ • p t = q s ∧
      Real.cos δ • p t + Real.sin δ • q t = p s := by
  have hf := h.hasDerivAt_eccentricPhase hk
  have hq := h.hasDerivAt_centered k
  have hp := h.hasDerivAt_tangent hk
  refine ⟨rotated_eq hf hq hp s t, ?_⟩
  have h₁ (u : ℝ) : HasDerivAt (tangent k x v)
      ((k / ‖x u‖) • (-centered μ k x v u)) u := by simpa using hp u
  have h₂ (u : ℝ) : HasDerivAt (fun t => -centered μ k x v t)
      (-(k / ‖x u‖) • tangent k x v u) u := by
    rw [neg_smul]
    exact (hq u).neg
  simpa using rotated_eq (p := fun t => -centered μ k x v t) hf h₁ h₂ s t

/-- After a full turn both position and velocity return to their initial values. -/
lemma return_of_full_turn (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0)) (hk₀ : 0 < k)
    {s t : ℝ} (ht : eccentricPhase μ k x v t - eccentricPhase μ k x v s = 2 * Real.pi) :
    x t = x s ∧ v t = v s := by
  obtain ⟨hq, hp⟩ := h.rotation hk s t
  simp only [ht, Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, sub_zero, add_zero,
    centered, tangent] at hq hp
  have hx := smul_right_injective V (pow_ne_zero 2 hk₀.ne') (add_right_cancel hq)
  rw [hx] at hp
  exact ⟨hx, smul_right_injective V (mul_ne_zero hk₀.ne' (norm_ne_zero_iff.mpr (h.ne_zero s))) hp⟩

/-!
## D. The least positive period
-/

omit h in
private lemma cos_eq_one_of_fixed {q p : V} {δ : ℝ} (hp : p ≠ 0)
    (h₁ : Real.cos δ • q - Real.sin δ • p = q)
    (h₂ : Real.cos δ • p + Real.sin δ • q = p) :
    Real.cos δ = 1 := by
  have hz : ((1 - Real.cos δ) ^ 2 + Real.sin δ ^ 2) • p = 0 := by
    calc
      _ = (1 - Real.cos δ) • (p - (Real.cos δ • p + Real.sin δ • q)) +
          Real.sin δ • (q - (Real.cos δ • q - Real.sin δ • p)) := by module
      _ = 0 := by rw [h₁, h₂]; simp
  have he := (smul_eq_zero.mp hz).resolve_right hp
  linarith [Real.sin_sq_add_cos_sq δ]

/-- A position period is also a velocity period. Thus at a period the oscillating correction
to the linear part of the eccentric anomaly cancels. -/
lemma cos_mean_motion_mul_period (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0))
    (hk₀ : 0 < k) (hv₀ : v 0 ≠ 0) {T : ℝ} (hT : Function.Periodic x T) :
    Real.cos (k ^ 3 / μ * T) = 1 := by
  have hx : x T = x 0 := by simpa using hT 0
  have hv : v T = v 0 := by
    have hd := (h.velocity (0 + T)).comp_add_const 0 T
    rw [show (fun t => x (t + T)) = x from funext hT, zero_add] at hd
    exact hd.unique (h.velocity 0)
  have hδ : eccentricPhase μ k x v T - eccentricPhase μ k x v 0 = k ^ 3 / μ * T := by
    rw [eccentricPhase, eccentricPhase, hx, hv]
    ring
  have hp : tangent k x v 0 ≠ 0 :=
    smul_ne_zero (mul_ne_zero hk₀.ne' (norm_ne_zero_iff.mpr (h.ne_zero 0))) hv₀
  have hq : centered μ k x v T = centered μ k x v 0 := by simp only [centered, hx]
  have hpt : tangent k x v T = tangent k x v 0 := by simp only [tangent, hx, hv]
  obtain ⟨h₁, h₂⟩ := h.rotation hk 0 T
  rw [hδ, hq, hpt] at h₁ h₂
  exact cos_eq_one_of_fixed hp h₁ h₂

/-- One full turn takes `2π μ / k³` from every starting time. -/
lemma periodic (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0)) (hk₀ : 0 < k) :
    Function.Periodic x (2 * Real.pi * μ / k ^ 3) := by
  intro s
  obtain ⟨t, ht⟩ := h.exists_full_turn hk hk₀ s
  obtain ⟨hx, hv⟩ := h.return_of_full_turn hk hk₀ ht
  have hμ := h.mu_pos
  rw [eccentricPhase, eccentricPhase, hx, hv] at ht
  have he : s + 2 * Real.pi * μ / k ^ 3 = t := by
    field_simp at ht ⊢
    linarith
  rw [he, hx]

/-- No shorter positive time is a period of the position. -/
lemma isLeast_period (hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0))
    (hk₀ : 0 < k) (hv₀ : v 0 ≠ 0) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} (2 * Real.pi * μ / k ^ 3) := by
  have hμ := h.mu_pos
  refine ⟨⟨by positivity, h.periodic hk hk₀⟩, ?_⟩
  rintro T ⟨hT, hp⟩
  by_contra! hlt
  have hl : 0 < k ^ 3 / μ * T := by positivity
  have hu : k ^ 3 / μ * T < 2 * Real.pi := by
    field_simp at hlt ⊢
    linarith
  have hc := h.cos_mean_motion_mul_period hk hk₀ hv₀ hp
  exact hl.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hu).mp hc)

/-- The least positive period and the semi-major axis determined by the initial
specific energy obey Kepler's third law. -/
lemma period_law (hv₀ : v 0 ≠ 0) :
    let a := μ / (-2 * specificEnergy μ (x 0) (v 0))
    ∃ T : ℝ, IsLeast {P : ℝ | 0 < P ∧ Function.Periodic x P} T ∧
      T ^ 2 * μ = 4 * Real.pi ^ 2 * a ^ 3 := by
  let k := Real.sqrt (-2 * specificEnergy μ (x 0) (v 0))
  have hpos := mul_pos_of_neg_of_neg (by norm_num : (-2 : ℝ) < 0) h.bound
  have hk : k ^ 2 = -2 * specificEnergy μ (x 0) (v 0) := Real.sq_sqrt hpos.le
  refine ⟨_, h.isLeast_period hk (Real.sqrt_pos.2 hpos) hv₀, ?_⟩
  rw [← hk]
  ring

end IsBoundOrbit
end ClassicalMechanics.Kepler
