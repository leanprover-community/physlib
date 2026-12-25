/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic

/-!
# Harmonic oscillator with time-dependent stiffness

## i. Overview

An externally controlled stiffness `k : Time → ℝ` changes the mechanical energy even
when there is no damping. Along a smooth solution of `m x'' + k(t) x = 0`, the
energy changes at the rate `k'(t) ‖x(t)‖² / 2`.

## ii. Key results

- `varyingEnergy_const` specializes to the existing constant-stiffness energy.
- `varyingEnergy_hasDerivAt` gives the power due to changing stiffness along a solution.
- `varyingEnergy_antitone` proves that softening cannot increase mechanical energy.

## iii. Table of contents

- A. Mechanical energy and power

## iv. References

* Landau & Lifshitz, Mechanics, section 21. [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics
namespace HarmonicOscillator
open Real InnerProductSpace Time

/-!
## A. Mechanical energy and power
-/

/-- Mechanical energy with externally specified mass and time-dependent stiffness. -/
noncomputable def varyingEnergy (m : ℝ) (k : Time → ℝ)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (t : Time) : ℝ :=
  (m / 2) * ⟪∂ₜ x t, ∂ₜ x t⟫_ℝ + (1 / 2 : ℝ) * (k t * ⟪x t, x t⟫_ℝ)

/-- The time-dependent model specializes to the existing energy when stiffness is constant. -/
lemma varyingEnergy_const (S : HarmonicOscillator)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (t : Time) :
    varyingEnergy S.m (fun _ => S.k) x t = S.energy x t := by
  rw [S.energy_eq_norm_sq]
  simp only [varyingEnergy, real_inner_self_eq_norm_sq]
  ring

/-- The exact power delivered by changing stiffness, without a damping force. -/
lemma varyingEnergy_hasDerivAt (m : ℝ) (k : Time → ℝ)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (t : Time)
    (hx : ContDiff ℝ 2 x) (hk : DifferentiableAt ℝ k t)
    (hEOM : m • ∂ₜ (∂ₜ x) t + k t • x t = 0) :
    HasDerivAt (fun s : ℝ => varyingEnergy m k x ⟨s⟩)
      ((1 / 2 : ℝ) * ∂ₜ k t * ‖x t‖ ^ 2) t.val := by
  have hx' : DifferentiableAt ℝ x t := (hx.differentiable (by norm_num)).differentiableAt
  have hv : DifferentiableAt ℝ (∂ₜ x) t :=
    (Time.deriv_differentiable_of_contDiff_two x hx).differentiableAt
  have hk' := Time.hasDerivAt_mk_of_differentiableAt hk
  have hp := Time.hasDerivAt_mk_of_differentiableAt
    (f := fun s => ⟪x s, x s⟫_ℝ) (t := t) (by fun_prop)
  have hq := Time.hasDerivAt_mk_of_differentiableAt
    (f := fun s => ⟪∂ₜ x s, ∂ₜ x s⟫_ℝ) (t := t) (by fun_prop)
  rw [Time.deriv_inner hx' hx'] at hp
  rw [Time.deriv_inner hv hv] at hq
  have h := (hq.const_mul (m / 2)).add ((hk'.mul hp).const_mul (1 / 2 : ℝ))
  have hz : ⟪∂ₜ x t, m • ∂ₜ (∂ₜ x) t + k t • x t⟫_ℝ = 0 := by rw [hEOM, inner_zero_right]
  simp only [inner_add_right, inner_smul_right] at hz
  convert h using 1
  · rfl
  · change (1 / 2 : ℝ) * ∂ₜ k t * ‖x t‖ ^ 2 =
        (m / 2) * (⟪∂ₜ (∂ₜ x) t, ∂ₜ x t⟫_ℝ + ⟪∂ₜ x t, ∂ₜ (∂ₜ x) t⟫_ℝ) +
          (1 / 2 : ℝ) * (∂ₜ k t * ⟪x t, x t⟫_ℝ +
            k t * (⟪∂ₜ x t, x t⟫_ℝ + ⟪x t, ∂ₜ x t⟫_ℝ))
    rw [← real_inner_self_eq_norm_sq, real_inner_comm (∂ₜ x t) (∂ₜ (∂ₜ x) t),
      real_inner_comm (∂ₜ x t) (x t)]
    linear_combination -hz

/-- Monotonically softening a spring cannot increase mechanical energy. -/
lemma varyingEnergy_antitone (m : ℝ) (k : Time → ℝ)
    (x : Time → EuclideanSpace ℝ (Fin 1))
    (hx : ContDiff ℝ 2 x) (hk : Differentiable ℝ k)
    (hEOM : ∀ t, m • ∂ₜ (∂ₜ x) t + k t • x t = 0)
    (hsoft : ∀ t, ∂ₜ k t ≤ 0) :
    Antitone (fun s : ℝ => varyingEnergy m k x ⟨s⟩) := by
  apply antitone_of_hasDerivAt_nonpos
    (f' := fun s => (1 / 2 : ℝ) * ∂ₜ k ⟨s⟩ * ‖x ⟨s⟩‖ ^ 2)
  · intro s
    exact varyingEnergy_hasDerivAt m k x ⟨s⟩ hx hk.differentiableAt (hEOM _)
  · intro s
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hsoft _)) (sq_nonneg _)

end HarmonicOscillator
end ClassicalMechanics
