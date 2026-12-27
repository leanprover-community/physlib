/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Physlib.ClassicalMechanics.Pendulum.CoplanarDoublePendulum.Basic
/-!

# Equilibria of the coplanar double pendulum

The configurations at which the double pendulum can rest.

## i. Overview

A motion holding both angles fixed has no angular velocity and no angular acceleration, so by
`CoplanarDoublePendulum.eulerLagrangeOp_lagrangian_eq` it solves the equations of motion exactly
when both generalized forces vanish. These are the gravitational torques
`-(m₁ + m₂) g ℓ₁ sin φ₁` and `-m₂ g ℓ₂ sin φ₂`, so each string must point straight down or
straight up, giving four equilibria, as for the simple pendulum in the module
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Equilibria`.

## ii. Key results

- `equationOfMotion_const_iff` : a constant motion solves the equations of motion exactly when
  the sines of both angles vanish.

## iii. Table of contents

- A. The four equilibria

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §5, Problem 1. [ref: landau_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics

namespace CoplanarDoublePendulum

open Time

variable (P : CoplanarDoublePendulum)

/-!
## A. The four equilibria
-/

/-- Holding both angles fixed solves the equations of motion exactly when each string points
straight down or straight up, so that gravity exerts no torque on either string. With two
choices per string this gives four equilibria. -/
lemma equationOfMotion_const_iff (h₁ : P.ℓ₁ ≠ 0) (h₂ : P.ℓ₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EquationOfMotion P (fun _ => x) ↔ Real.sin (x 0) = 0 ∧ Real.sin (x 1) = 0 := by
  have hm := (add_pos P.m₁_pos P.m₂_pos).ne'
  have hm₂ := P.m₂_pos.ne'
  have hg := P.g_pos.ne'
  simp only [EquationOfMotion, eulerLagrangeOp_lagrangian_eq, Time.deriv_const]
  constructor
  · intro h
    have e₀ := congrArg (· 0) (h 0)
    have e₁ := congrArg (· 1) (h 0)
    simp at e₀ e₁
    exact ⟨by simpa [hm, hg, h₁] using e₀, by simpa [hm₂, hg, h₂] using e₁⟩
  · rintro ⟨s₀, s₁⟩ t
    ext i
    fin_cases i <;> simp [s₀, s₁]

end CoplanarDoublePendulum

end ClassicalMechanics
