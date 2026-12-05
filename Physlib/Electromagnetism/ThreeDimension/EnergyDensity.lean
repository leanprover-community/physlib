/-
Copyright (c) 2026 Morgan Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Morgan Tang
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.Electromagnetism.ThreeDimension.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Electromagnetic energy density in three dimensions

Defines the three-dimensional electromagnetic field energy density `u_EM` and computes its
pointwise time derivative for smooth potentials.

## i. Overview

This module defines the pointwise electromagnetic energy density
`u_EM = (ε₀ / 2) ⟪E, E⟫ + (1 / (2 μ₀)) ⟪B, B⟫` for a three-dimensional electromagnetic potential
in free space, and establishes its time derivative formula used in Poynting's theorem.

## ii. Key results

- `energyDensity` : Pointwise electromagnetic energy density `u_EM`.
- `deriv_energyDensity` : Time derivative of `energyDensity` in terms of `∂ₜ E` and `∂ₜ B`.

## iii. Table of contents

- A. Electromagnetic energy density
- B. Time derivative of the energy density

## iv. References

- J. D. Jackson, "Classical Electrodynamics", 3rd ed., Wiley (1999), Section 6.7.

-/

@[expose] public section

namespace Electromagnetism
namespace ThreeDimension

open Time Space ElectromagneticPotential ContDiff

variable {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)

local notation "E" => V.electricField 𝓕.c
local notation "B" => V.magneticField 𝓕.c
local notation "ε₀" => 𝓕.ε₀
local notation "μ₀" => 𝓕.μ₀

/-!

## A. Electromagnetic energy density

-/

/-- Electromagnetic energy density `u_EM = (ε₀ / 2) ⟪E, E⟫ + (1 / (2 μ₀)) ⟪B, B⟫`. -/
noncomputable def energyDensity (t : Time) (x : Space 3) : ℝ :=
  (ε₀ / 2) * inner ℝ (E t x) (E t x) + (1 / (2 * μ₀)) * inner ℝ (B t x) (B t x)

/-!

## B. Time derivative of the energy density

-/

/-- Pointwise time derivative of the three-dimensional electromagnetic energy density. -/
lemma deriv_energyDensity (t : Time) (x : Space 3) (hV : ContDiff ℝ 2 V) :
    ∂ₜ (fun s => energyDensity (𝓕 := 𝓕) V s x) t =
      ε₀ * inner ℝ (∂ₜ (fun s => E s x) t) (E t x) +
      (1 / μ₀) * inner ℝ (∂ₜ (fun s => B s x) t) (B t x) := by
  have hE_t : Differentiable ℝ (fun s => E s x) := by fun_prop
  have hB_t : Differentiable ℝ (fun s => B s x) := by fun_prop
  have hEE_t : DifferentiableAt ℝ (fun s => inner ℝ (E s x) (E s x)) t := by fun_prop
  have hBB_t : DifferentiableAt ℝ (fun s => inner ℝ (B s x) (B s x)) t := by fun_prop
  unfold energyDensity
  rw [Time.deriv_add
      (fun s => (ε₀ / 2) * inner ℝ (E s x) (E s x))
      (fun s => (1 / (2 * μ₀)) * inner ℝ (B s x) (B s x))
      (hEE_t.const_mul _) (hBB_t.const_mul _)]
  have h1 : ∂ₜ (fun s => (ε₀ / 2) * inner ℝ (E s x) (E s x)) t =
      (ε₀ / 2) * ∂ₜ (fun s => inner ℝ (E s x) (E s x)) t := by
    simpa [mul_comm] using
      Time.deriv_mul_const (fun s => inner ℝ (E s x) (E s x)) (ε₀ / 2) hEE_t
  have h2 : ∂ₜ (fun s => (1 / (2 * μ₀)) * inner ℝ (B s x) (B s x)) t =
      (1 / (2 * μ₀)) * ∂ₜ (fun s => inner ℝ (B s x) (B s x)) t := by
    simpa [mul_comm] using
      Time.deriv_mul_const (fun s => inner ℝ (B s x) (B s x)) (1 / (2 * μ₀)) hBB_t
  rw [h1, h2, Time.deriv_inner (hE_t t) (hE_t t), Time.deriv_inner (hB_t t) (hB_t t),
      real_inner_comm (E t x), real_inner_comm (B t x)]
  have hμ : μ₀ ≠ 0 := 𝓕.μ₀_ne_zero
  field_simp
  ring

end ThreeDimension
end Electromagnetism
