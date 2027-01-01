/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Physlib.ClassicalMechanics.Pendulum.CoplanarDoublePendulum
/-!

# Small-angle motion of the coplanar double pendulum

The double pendulum linearized about its hanging configuration.

## i. Overview

Near the hanging configuration the generalized forces of the double pendulum are
`-(m₁ + m₂) g ℓ₁ sin φ₁ ≈ -(m₁ + m₂) g ℓ₁ φ₁` and `-m₂ g ℓ₂ sin φ₂ ≈ -m₂ g ℓ₂ φ₂`, and the
terms quadratic in the angular velocities are negligible. The equations of motion of
`CoplanarDoublePendulum.equationOfMotion_iff` then linearize to `M q̈ + K q = 0`, with `M` the
mass matrix at the hanging configuration and `K` the stiffness matrix.

The linearization is not an ansatz: `fderiv_gradient_lagrangian_position_zero` shows that the
derivative of the generalized force at the hanging configuration is exactly `-K`, as for the
torque of the simple pendulum in `SimplePendulum.fderiv_torque_zero_apply`.

## ii. Key results

- `stiffnessMatrix` is the matrix `K`, and `posDef_stiffnessMatrix` shows it is positive
  definite for positive lengths: the hanging configuration is a stable equilibrium.
- `fderiv_gradient_lagrangian_position_zero` identifies `-K` with the derivative of the
  generalized force at the hanging configuration.
- `LinearizedEquationOfMotion` is the linearized system `M q̈ + K q = 0`.

## iii. Table of contents

- A. The stiffness matrix
- B. The linearized equations of motion

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §23. [ref: landau_mechanics]
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.SmallAngle`, whose
  linearization of the simple pendulum this module follows.

-/

@[expose] public section

namespace ClassicalMechanics

namespace CoplanarDoublePendulum

open Matrix

variable (P : CoplanarDoublePendulum)

/-!
## A. The stiffness matrix

The potential energy `-(m₁ + m₂) g ℓ₁ cos φ₁ - m₂ g ℓ₂ cos φ₂` has, at the hanging
configuration, a diagonal Hessian, because each angle enters it through its own term.
-/

/-- The stiffness matrix of the double pendulum: the Hessian of the potential energy at the
hanging configuration. -/
noncomputable def stiffnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![(P.m₁ + P.m₂) * P.g * P.ℓ₁, P.m₂ * P.g * P.ℓ₂]

/-- The stiffness matrix is positive definite when both lengths are positive: the hanging
configuration is a stable equilibrium. -/
lemma posDef_stiffnessMatrix (h₁ : 0 < P.ℓ₁) (h₂ : 0 < P.ℓ₂) : (stiffnessMatrix P).PosDef := by
  have := P.m₁_pos
  have := P.m₂_pos
  have := P.g_pos
  rw [stiffnessMatrix, posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp <;> positivity

/-- The derivative at the hanging configuration of `x ↦ -(c sin (x j))`, the shape of each
generalized force, is `w ↦ -(c w j)`. -/
lemma fderiv_neg_mul_sin_coord_zero (c : ℝ) (j : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => -(c * Real.sin (x j))) 0 w = -(c * w j) := by
  have h := (((Real.hasDerivAt_sin 0).comp_hasFDerivAt_of_eq (0 : EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (by simp)).const_mul c).neg
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) => -(c * Real.sin (x j))) =
    -fun y => c * (Real.sin ∘ EuclideanSpace.proj (𝕜 := ℝ) j) y from rfl, h.fderiv]
  simp

/-- The linearization is differentiation: at rest, the derivative of the generalized force at
the hanging configuration is minus the stiffness matrix. -/
lemma fderiv_gradient_lagrangian_position_zero (t : Time) (i : Fin 2)
    (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x => gradient (fun y => lagrangian P t y 0) x i) 0 w =
      -(stiffnessMatrix P *ᵥ w.ofLp) i := by
  simp only [gradient_lagrangian_position_eq]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply, mul_zero, zero_mul, neg_zero,
      zero_sub, Matrix.cons_val_zero]
    rw [fderiv_neg_mul_sin_coord_zero]
    simp [stiffnessMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply, mul_zero, zero_mul, zero_sub,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [fderiv_neg_mul_sin_coord_zero]
    simp [stiffnessMatrix, mulVec, dotProduct, Fin.sum_univ_two]

/-!
## B. The linearized equations of motion
-/

open Time

/-- The equations of motion of the double pendulum linearized about the hanging configuration:
`M q̈ + K q = 0`, with `M` the mass matrix there and `K` the stiffness matrix. -/
def LinearizedEquationOfMotion (q : Time → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t, massMatrix P 0 *ᵥ (∂ₜ (∂ₜ q) t).ofLp + stiffnessMatrix P *ᵥ (q t).ofLp = 0

end CoplanarDoublePendulum

end ClassicalMechanics
