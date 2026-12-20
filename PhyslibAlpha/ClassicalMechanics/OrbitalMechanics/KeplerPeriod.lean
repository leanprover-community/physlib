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

## iii. Table of contents

- A. The eccentric anomaly
- B. A full turn in finite time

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

end IsBoundOrbit
end ClassicalMechanics.Kepler
