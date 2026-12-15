/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import PhyslibAlpha.Cosmology.Inflation.Perturbations.ScalarSector
public import PhyslibAlpha.QFT.Quadratic.OneMode

/-!
# Comoving curvature perturbations

Use the reduced scalar coefficients as one canonical bosonic mode.

## i. Overview

The pump field has z² = 2a² Gₛ and the sound speed satisfies c² = Fₛ/Gₛ.
The background and propagation speed may vary with time. No vacuum choice
is needed to eliminate auxiliary fields or derive the mode equation.

## ii. Key results

- `conformal` translates the reduced cosmic-time bulk action.
- `mukhanov_sasaki` derives the equation for zζ.
- `ScalarSector.conformal` computes the normalization and changes clocks.

## iii. Table of contents

- A. The physical scalar
- B. Canonical variable
- C. Changing clocks

## iv. References

- Kobayashi, Yamaguchi and Yokoyama, [Generalized G-inflation](https://arxiv.org/pdf/1105.5723#page=9),
  Eqs. (4.24) and (4.29)–(4.33). [ref: kobayashi2011]
- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex Filter Set QFT.Quadratic QFT.Quadratic.OneMode
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Cosmology.Inflation.Perturbations.Curvature

/-!
## A. The physical scalar
-/

/-- Squared frequency (ck)² in conformal time. -/
def squaredFrequency (c : ℝ → ℝ) (k t : ℝ) := (c t * k)^2

/-- The scalar action after constraints, with pump field z. -/
def reduced (z c : ℝ → ℝ) (k : ℝ) := action (fun t => z t ^ 2) (squaredFrequency c k)

lemma conformal {a G F : ℝ} (ha : a ≠ 0) (z c : ℝ → ℝ) (k t q u : ℝ)
    (hz : z t^2 = 2*a^2*G) (hc : G*(c t)^2 = F) :
    density (reduced z c k) t (fun _ => (q:ℂ)) (fun _ => (u:ℂ)) =
      ((a * (a^3 * (G*(u/a)^2 - F*k^2/a^2*q^2)) : ℝ) : ℂ) := by
  rw [reduced, lagrangian, hz, ← hc, squaredFrequency]
  push_cast
  have hn := ofReal_ne_zero.mpr ha
  field_simp

/-- From the stationary lapse and shift to the physical action in conformal
time, retaining the exact cosmic-time derivative. The symbols T and τ refer
to the same event and u is the conformal velocity. -/
lemma from_constraints {a G F S Θ k n β T d : ℝ} (ha : a ≠ 0)
    (hk : k ≠ 0) (hΘ : Θ ≠ 0) {q B z c : ℝ → ℝ} {τ u : ℝ}
    (hq : HasDerivAt q (u/a) T) (hb : HasDerivAt B d T)
    (hB : B T = a * G^2 / Θ)
    (hs : Constraints.Stationary a G F S Θ k (q T) (u/a) n β)
    (hz : z τ^2 = 2*a^2*Constraints.kinetic G S Θ)
    (hc : Constraints.kinetic G S Θ * (c τ)^2 = Constraints.gradient a F d) :
    density (reduced z c k) τ (fun _ => (q T:ℂ)) (fun _ => (u:ℂ)) =
      ((a * (Constraints.raw a G F S Θ k (q T) (u/a) n β -
        deriv (fun x => B x*k^2*q x^2) T) : ℝ) : ℂ) := by
  rw [Constraints.eliminate ha hk hΘ hq hb hB hs, add_sub_cancel_right]
  exact conformal ha z c k τ (q T) u hz hc

/-!
## B. Canonical variable
-/

/-- The reduced action gives the divergence-form equation for ζ with weight z². -/
lemma euler_reduced_iff (z c : ℝ → ℝ) (k : ℝ) (q u : ℝ → ℂ) (t : ℝ) :
    Euler (reduced z c k) (lift q) (lift u) t ↔
      HasDerivAt q (u t) t ∧ HasDerivAt (fun x => ((z x ^ 2 : ℝ) : ℂ) * u x)
        (-((z t ^ 2 : ℝ) : ℂ) * squaredFrequency c k t * q t) t :=
  OneMode.equation_iff (fun x => z x^2) (squaredFrequency c k) q u t

/-- Velocity of the canonical variable v = zζ. -/
def velocity (z dz : ℝ → ℝ) (q u : ℝ → ℂ) (t : ℝ) := dz t * q t + z t * u t

lemma mukhanov_sasaki {z dz c : ℝ → ℝ} {k t ddz : ℝ} {q u : ℝ → ℂ}
    (hz : z t ≠ 0) (hd : HasDerivAt z (dz t) t) (hdd : HasDerivAt dz ddz t)
    (he : Euler (reduced z c k) (lift q) (lift u) t) :
    HasDerivAt (fun x => (z x:ℂ) * q x) (velocity z dz q u t) t ∧
    HasDerivAt (velocity z dz q u)
      (((ddz:ℂ) / z t - squaredFrequency c k t) * (z t * q t)) t := by
  have h := (euler_reduced_iff z c k q u t).mp he
  have hn := ofReal_ne_zero.mpr hz
  refine ⟨hd.ofReal_comp.mul h.1, ?_⟩
  have hv := (hdd.ofReal_comp.mul h.1).add (h.2.div hd.ofReal_comp hn)
  apply (hv.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [ofReal_pow]
    field_simp
    ring
  · filter_upwards [hd.continuousAt.eventually_ne hz] with x hx
    have := ofReal_ne_zero.mpr hx
    simp only [velocity, Pi.div_apply, Pi.mul_apply, Pi.add_apply, ofReal_pow]
    field_simp

end Cosmology.Inflation.Perturbations.Curvature

/-!
## C. Changing clocks
-/

namespace Cosmology.Inflation.Perturbations.ScalarSector

variable {s : ScalarSector} {k : ℝ} {q : ℝ → ℝ}

/-- For a clock T with dT/dτ = a, the reduced conformal density is the
cosmic density minus the boundary derivative, multiplied by the Jacobian. -/
lemma conformal {T : ℝ → ℝ} {τ : ℝ} (hT : HasDerivAt T (s.a (T τ)) τ)
    (ha : s.a (T τ) ≠ 0) (hk : k ≠ 0) (hm : s.theta (T τ) ≠ 0)
    (hq : DifferentiableAt ℝ q (T τ)) (hb : DifferentiableAt ℝ s.mixing (T τ))
    (hg : 0 < s.kinetic (T τ)) (hf : 0 ≤ s.gradient (T τ)) :
    density (Curvature.reduced (s.pump ∘ T) (s.soundSpeed ∘ T) k) τ
      (fun _ => (q (T τ) : ℂ)) (fun _ => ((deriv (q ∘ T) τ : ℝ) : ℂ)) =
      ((s.a (T τ) * (s.raw k q (T τ) (s.auxiliary k q (T τ)) -
        deriv (s.boundary k q) (T τ)) : ℝ) : ℂ) := by
  rw [eliminate ha hk hm hq hb, add_sub_cancel_right]
  have hz : (s.pump ∘ T) τ ^ 2 = 2 * s.a (T τ) ^ 2 * s.kinetic (T τ) :=
    Real.sq_sqrt (by positivity)
  have hc : s.kinetic (T τ) * (s.soundSpeed ∘ T) τ ^ 2 = s.gradient (T τ) := by
    rw [Function.comp_apply, soundSpeed, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hg.ne']
  rw [Curvature.conformal ha _ _ _ _ _ _ hz hc, (hq.hasDerivAt.comp τ hT).deriv,
    mul_div_cancel_right₀ _ ha]

end Cosmology.Inflation.Perturbations.ScalarSector
