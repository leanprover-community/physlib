/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Relativity.Special.ProperTime
public import Physlib.Relativity.Tensors.RealTensor.Velocity.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
/-!

# Worldlines

The worldline of a massive particle in special relativity, parametrized by its proper time.

## i. Overview

A worldline is a curve `τ ↦ X(τ)` in the spacetime `SpaceTime d` of Physlib, along which a
massive particle moves. Its parameter `τ` is the proper time of the particle, measured in
seconds. The tangent `dX/dτ` is then future directed and has Minkowski norm `c`, with the metric
`η = diag(1, -1, …, -1)` of Physlib. The four-velocity of the particle is `U = dX/dτ = c u`, where
`u` is a dimensionless element of `Lorentz.Velocity d`.

The four-velocity is determined by the curve, and is defined here from its derivative. A
worldline can also be given by a curve together with a candidate four-velocity `u` that satisfies
`dX/dτ = c u`; the constructor `Worldline.ofHasDerivAt` does this.

The proper time along the straight segment between two events is in Physlib
`SpaceTime.properTimeBetween c q p = √⟪p - q, p - q⟫ₘ / c`, the Minkowski interval divided by `c`.
On a worldline in uniform motion, it is `τ₂ - τ₁` for the events at the proper times `τ₁ ≤ τ₂`.

## ii. Key results

- `SpaceTime.Worldline` : A curve in spacetime parametrized by proper time.
- `SpaceTime.Worldline.fourVelocity` : The dimensionless four-velocity `u = (1 / c) dX/dτ`.
- `SpaceTime.Worldline.hasDerivAt` : The rate of change of the event is `c u`.
- `SpaceTime.Worldline.ofHasDerivAt` : The worldline of a curve with a given four-velocity.
- `SpaceTime.Worldline.properTimeBetween_eq_of_fourVelocity_const` : In uniform motion, Physlib's
  proper time between two events of the worldline is the elapsed proper time.

## iii. Table of contents

- A. Worldlines and their four-velocity
- B. The worldline of a curve with a given four-velocity
- C. Uniform motion

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 11.3, equation
  (11.26) on page 528 for the proper time of a particle, and section 11.4, equation (11.36) on
  page 532 for its four-velocity `U = dx/dτ = (γ c, γ v)`, which is `c u` here.
  [ref: jackson_1999]
-/

@[expose] public section

namespace SpaceTime

open Lorentz Vector

/-!

## A. Worldlines and their four-velocity

-/

/-- A worldline in the spacetime `SpaceTime d`, parametrized by the proper time `τ`, for the
speed of light `c`. The curve `X` is differentiable, and its tangent `dX/dτ` is future directed
with Minkowski norm `c`, so that `⟪dX/dτ, dX/dτ⟫ₘ = c²`. -/
structure Worldline (d : ℕ) (c : SpeedOfLight) where
  /-- The event `X(τ)` at the proper time `τ`. -/
  toFun : ℝ → SpaceTime d
  /-- The worldline is a differentiable curve. -/
  differentiable : Differentiable ℝ toFun
  /-- The tangent has Minkowski norm `c`: the parameter is the proper time. -/
  minkowskiProduct_deriv : ∀ τ, ⟪deriv toFun τ, deriv toFun τ⟫ₘ = (c : ℝ) ^ 2
  /-- The tangent is future directed. -/
  timeComponent_deriv_pos : ∀ τ, 0 < (deriv toFun τ).timeComponent

namespace Worldline

variable {d : ℕ} {c : SpeedOfLight}

/-- A worldline is the function `τ ↦ X(τ)` from proper time to spacetime. -/
instance : CoeFun (Worldline d c) (fun _ => ℝ → SpaceTime d) := ⟨toFun⟩

/-- The dimensionless four-velocity `u = (1 / c) dX/dτ` of the worldline `X` at the proper time
`τ`, an element of `Lorentz.Velocity d`. The four-velocity in SI units is `c u`. -/
noncomputable def fourVelocity (X : Worldline d c) (τ : ℝ) : Lorentz.Velocity d :=
  ⟨(c : ℝ)⁻¹ • deriv X τ, by
    refine Velocity.mem_iff.2 ⟨?_, ?_⟩
    · rw [minkowskiProduct_smul_self, X.minkowskiProduct_deriv τ, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 c.pos.ne')]
    · rw [timeComponent, apply_smul]
      exact mul_pos (inv_pos.2 c.pos) (X.timeComponent_deriv_pos τ)⟩

/-- The four-velocity is `(1 / c) dX/dτ`. -/
lemma coe_fourVelocity (X : Worldline d c) (τ : ℝ) :
    (X.fourVelocity τ : Vector d) = (c : ℝ)⁻¹ • deriv X τ := rfl

/-- The rate of change of the event with the proper time is `c u`, the four-velocity in SI
units. -/
lemma hasDerivAt (X : Worldline d c) (τ : ℝ) :
    HasDerivAt X ((c : ℝ) • (X.fourVelocity τ : Vector d)) τ := by
  rw [coe_fourVelocity, smul_inv_smul₀ c.pos.ne']
  exact (X.differentiable τ).hasDerivAt

/-!

## B. The worldline of a curve with a given four-velocity

-/

/-- The worldline of a curve `X` that satisfies `dX/dτ = c u` with a four-velocity
`u(τ)` in `Lorentz.Velocity d`. -/
noncomputable def ofHasDerivAt (X : ℝ → SpaceTime d) (u : ℝ → Lorentz.Velocity d)
    (h : ∀ τ, HasDerivAt X ((c : ℝ) • (u τ : Vector d)) τ) : Worldline d c where
  toFun := X
  differentiable τ := (h τ).differentiableAt
  minkowskiProduct_deriv τ := by
    rw [(h τ).deriv, minkowskiProduct_smul_self, Velocity.minkowskiProduct_self_eq_one, mul_one]
  timeComponent_deriv_pos τ := by
    rw [(h τ).deriv, timeComponent, apply_smul]
    exact mul_pos c.pos (Velocity.timeComponent_pos (u τ))

/-- The worldline of a curve `X` with `dX/dτ = c u` is the curve `X`. -/
@[simp]
lemma ofHasDerivAt_apply (X : ℝ → SpaceTime d) (u : ℝ → Lorentz.Velocity d)
    (h : ∀ τ, HasDerivAt X ((c : ℝ) • (u τ : Vector d)) τ) (τ : ℝ) :
    ofHasDerivAt X u h τ = X τ := rfl

/-- The four-velocity of the worldline of a curve `X` with `dX/dτ = c u` is `u`. -/
@[simp]
lemma fourVelocity_ofHasDerivAt (X : ℝ → SpaceTime d) (u : ℝ → Lorentz.Velocity d)
    (h : ∀ τ, HasDerivAt X ((c : ℝ) • (u τ : Vector d)) τ) (τ : ℝ) :
    (ofHasDerivAt X u h).fourVelocity τ = u τ := by
  ext1
  rw [coe_fourVelocity]
  change (c : ℝ)⁻¹ • deriv X τ = _
  rw [(h τ).deriv, inv_smul_smul₀ c.pos.ne']

/-!

## C. Uniform motion

-/

/-- In uniform motion with the four-velocity `u`, the event at the proper time `τ` is
`X(0) + τ c u`. -/
lemma eq_add_smul_of_fourVelocity_const (X : Worldline d c) {u : Lorentz.Velocity d}
    (hu : ∀ τ, X.fourVelocity τ = u) (τ : ℝ) :
    X τ = X 0 + (τ * c) • (u : Vector d) := by
  have hderiv (σ : ℝ) :
      HasDerivAt (fun σ => X σ - (σ * c) • (u : Vector d)) 0 σ := by
    have h1 := X.hasDerivAt σ
    rw [hu σ] at h1
    have h2 := ((hasDerivAt_mul_const (c : ℝ)).smul_const (u : Vector d) : HasDerivAt
      (fun σ : ℝ => (σ * c) • (u : Vector d)) ((c : ℝ) • (u : Vector d)) σ)
    convert h1.sub h2 using 1
    rw [sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun σ => (hderiv σ).differentiableAt)
    (fun σ => (hderiv σ).deriv) τ 0
  simp only [MulZeroClass.zero_mul, _root_.zero_smul, sub_zero] at hconst
  rw [← hconst]
  abel

/-- In uniform motion, Physlib's proper time `√⟪X(τ₂) - X(τ₁), X(τ₂) - X(τ₁)⟫ₘ / c` between the
events at the proper times `τ₁ ≤ τ₂` is `τ₂ - τ₁`. -/
lemma properTimeBetween_eq_of_fourVelocity_const (X : Worldline d c) {u : Lorentz.Velocity d}
    (hu : ∀ τ, X.fourVelocity τ = u) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    properTimeBetween c (X τ₁) (X τ₂) = τ₂ - τ₁ := by
  have hdiff : X τ₂ - X τ₁ = ((τ₂ - τ₁) * c) • (u : Vector d) := by
    rw [X.eq_add_smul_of_fourVelocity_const hu τ₂, X.eq_add_smul_of_fourVelocity_const hu τ₁,
      sub_mul, sub_smul]
    abel
  rw [properTimeBetween_eq_sqrt, hdiff, sqrt_minkowskiProduct_smul_self
    (mul_nonneg (sub_nonneg.2 h) c.pos.le), Velocity.minkowskiProduct_self_eq_one,
    Real.sqrt_one, mul_one, mul_div_cancel_right₀ _ c.val_ne_zero]

end Worldline

end SpaceTime
