/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
public import Physlib.ClassicalMechanics.Pendulum.CoplanarDoublePendulum.Basic
/-!

# Small-angle motion of the coplanar double pendulum

The double pendulum linearized about its hanging configuration.

## i. Overview

Near the hanging configuration the generalized forces of the double pendulum are
`-(m₁ + m₂) g ℓ₁ sin φ₁ ≈ -(m₁ + m₂) g ℓ₁ φ₁` and `-m₂ g ℓ₂ sin φ₂ ≈ -m₂ g ℓ₂ φ₂`, and the
terms quadratic in the angular velocities are negligible. The equations of motion of
`CoplanarDoublePendulum.equationOfMotion_iff` then linearize to `M q̈ + K q = 0`, with `M` the
mass matrix at the hanging configuration and `K` the stiffness matrix.

A normal mode is a direction `a` with `K a = μ M a`. Along it the linearized system reduces to
a single harmonic oscillator, whose mass and spring constant are the modal mass `aᵀ M a` and the
modal stiffness `aᵀ K a`. The solution theory of `HarmonicOscillator` then applies to each
normal mode.

The linearization is not an ansatz: `fderiv_gradient_lagrangian_position_zero` shows that the
derivative of the generalized force at the hanging configuration is exactly `-K`, as for the
torque of the simple pendulum in `SimplePendulum.fderiv_torque_zero_apply`.

## ii. Key results

- `stiffnessMatrix` is the matrix `K`, and `posDef_stiffnessMatrix` shows it is positive
  definite for positive lengths: the hanging configuration is a stable equilibrium.
- `fderiv_gradient_lagrangian_position_zero` identifies `-K` with the derivative of the
  generalized force at the hanging configuration.
- `LinearizedEquationOfMotion` is the linearized system `M q̈ + K q = 0`.
- `modeOscillator` is the harmonic oscillator of a normal mode, with the modal mass `aᵀ M a`
  and the modal stiffness `aᵀ K a`, and `linearizedEquationOfMotion_of_modeOscillator` shows
  that every motion of that oscillator along the amplitude `a` solves the linearized equations.
- `exists_normalMode_iff` shows that the squared angular frequencies `μ` of the normal modes
  are the roots of the characteristic polynomial `det (K - μ M)`.
- `exists_normalMode_iff_of_eq` finds `μ = (2 ∓ √2) g / ℓ` for equal masses and equal lengths,
  and `stiffnessMatrix_mulVec_inPhase` and `stiffnessMatrix_mulVec_antiPhase` give the two mode
  shapes `(1, ±√2)`.

## iii. Table of contents

- A. The stiffness matrix
- B. The linearized equations of motion
- C. Normal modes as harmonic oscillators
- D. The normal mode frequencies
- E. Equal masses and equal lengths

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

/-!
## C. Normal modes as harmonic oscillators
-/

open scoped ContDiff

/-- The harmonic oscillator of the normal mode along a nonzero amplitude `a`: its mass is the
modal mass `aᵀ M a` and its spring constant the modal stiffness `aᵀ K a`, both positive for
positive lengths. -/
noncomputable def modeOscillator (h₁ : 0 < P.ℓ₁) (h₂ : 0 < P.ℓ₂) (a : EuclideanSpace ℝ (Fin 2))
    (ha : a ≠ 0) : HarmonicOscillator where
  m := a.ofLp ⬝ᵥ massMatrix P 0 *ᵥ a.ofLp
  k := a.ofLp ⬝ᵥ stiffnessMatrix P *ᵥ a.ofLp
  m_pos := by
    simpa using (posDef_massMatrix P h₁.ne' h₂.ne' 0).dotProduct_mulVec_pos
      (x := a.ofLp) (by simpa using ha)
  k_pos := by
    simpa using (posDef_stiffnessMatrix P h₁ h₂).dotProduct_mulVec_pos
      (x := a.ofLp) (by simpa using ha)

/-- If `a` is a normal mode, `K a = μ M a`, then every smooth motion `x` of its harmonic
oscillator gives the solution `t ↦ x t • a` of the linearized equations of motion. -/
lemma linearizedEquationOfMotion_of_modeOscillator (h₁ : 0 < P.ℓ₁) (h₂ : 0 < P.ℓ₂)
    (a : EuclideanSpace ℝ (Fin 2)) (ha : a ≠ 0) (μ : ℝ)
    (hμ : stiffnessMatrix P *ᵥ a.ofLp = μ • (massMatrix P 0 *ᵥ a.ofLp))
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (h : (modeOscillator P h₁ h₂ a ha).EquationOfMotion x) :
    LinearizedEquationOfMotion P (fun s => x s 0 • a) := by
  set S := modeOscillator P h₁ h₂ a ha
  rw [S.equationOfMotion_iff_newtons_2nd_law x hx] at h
  have hd : Differentiable ℝ x := hx.differentiable (by simp)
  have hdd := Time.deriv_differentiable_of_contDiff x hx
  -- The eigenvalue is the ratio of the modal stiffness to the modal mass.
  have hμ' : μ = S.k / S.m := by
    rw [eq_div_iff S.m_pos.ne']
    change μ * (a.ofLp ⬝ᵥ massMatrix P 0 *ᵥ a.ofLp) = a.ofLp ⬝ᵥ stiffnessMatrix P *ᵥ a.ofLp
    rw [hμ, dotProduct_smul, smul_eq_mul]
  have hv : ∀ s, ∂ₜ (fun s => x s 0 • a) s = ∂ₜ x s 0 • a := fun s => by
    rw [Time.deriv_smul_const (by fun_prop), Time.deriv_euclid hd]
  intro t
  have hacc : ∂ₜ (∂ₜ fun s => x s 0 • a) t = ∂ₜ (∂ₜ x) t 0 • a := by
    rw [funext hv, Time.deriv_smul_const (by fun_prop), Time.deriv_euclid hdd]
  have hx0 := congrArg (· 0) (h t)
  simp [HarmonicOscillator.force_eq_linear] at hx0
  rw [hacc, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, mulVec_smul, hμ, smul_smul,
    ← add_smul]
  have : ∂ₜ (∂ₜ x) t 0 + x t 0 * μ = 0 := by
    rw [hμ']
    field_simp [S.m_pos.ne']
    linarith
  rw [this, zero_smul]

/-!
## D. The normal mode frequencies

A normal mode exists for the squared angular frequency `μ = ω ^ 2` exactly when `K - μ M` is
singular, which is a quadratic condition on `μ`.
-/

/-- The characteristic polynomial of the small oscillations, `det (K - μ M)`, as a quadratic
polynomial in the squared angular frequency `μ`. -/
lemma det_stiffnessMatrix_sub_smul_massMatrix (μ : ℝ) :
    (stiffnessMatrix P - μ • massMatrix P 0).det =
      P.m₁ * P.m₂ * P.ℓ₁ ^ 2 * P.ℓ₂ ^ 2 * μ ^ 2 -
        (P.m₁ + P.m₂) * P.m₂ * P.g * P.ℓ₁ * P.ℓ₂ * (P.ℓ₁ + P.ℓ₂) * μ +
        (P.m₁ + P.m₂) * P.m₂ * P.g ^ 2 * P.ℓ₁ * P.ℓ₂ := by
  rw [Matrix.det_fin_two]
  simp [stiffnessMatrix, massMatrix, diagonal]
  ring

/-- There is a normal mode `K a = μ M a` with a nonzero amplitude exactly when the squared
angular frequency `μ` is a root of the characteristic polynomial. -/
lemma exists_normalMode_iff (μ : ℝ) :
    (∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧
        stiffnessMatrix P *ᵥ a.ofLp = μ • (massMatrix P 0 *ᵥ a.ofLp)) ↔
      P.m₁ * P.m₂ * P.ℓ₁ ^ 2 * P.ℓ₂ ^ 2 * μ ^ 2 -
        (P.m₁ + P.m₂) * P.m₂ * P.g * P.ℓ₁ * P.ℓ₂ * (P.ℓ₁ + P.ℓ₂) * μ +
        (P.m₁ + P.m₂) * P.m₂ * P.g ^ 2 * P.ℓ₁ * P.ℓ₂ = 0 := by
  rw [← det_stiffnessMatrix_sub_smul_massMatrix, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, smul_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a.ofLp, by simpa using ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨WithLp.toLp 2 a, by simpa using ha, h⟩

/-!
## E. Equal masses and equal lengths
-/

/-- For two equal masses on two strings of equal length `ℓ`, the squared angular frequencies of
the normal modes are `(2 ∓ √2) g / ℓ`. -/
lemma exists_normalMode_iff_of_eq (hm : P.m₁ = P.m₂) (hℓ : P.ℓ₁ = P.ℓ₂) (hℓ₂ : P.ℓ₂ ≠ 0)
    (μ : ℝ) :
    (∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧
        stiffnessMatrix P *ᵥ a.ofLp = μ • (massMatrix P 0 *ᵥ a.ofLp)) ↔
      μ = (2 - √2) * P.g / P.ℓ₂ ∨ μ = (2 + √2) * P.g / P.ℓ₂ := by
  rw [exists_normalMode_iff, hm, hℓ]
  have hm₂ := P.m₂_pos.ne'
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- The characteristic polynomial factors over the two roots `(2 ∓ √2) g / ℓ`.
  have e : P.m₂ * P.m₂ * P.ℓ₂ ^ 2 * P.ℓ₂ ^ 2 * μ ^ 2 -
        (P.m₂ + P.m₂) * P.m₂ * P.g * P.ℓ₂ * P.ℓ₂ * (P.ℓ₂ + P.ℓ₂) * μ +
        (P.m₂ + P.m₂) * P.m₂ * P.g ^ 2 * P.ℓ₂ * P.ℓ₂ =
      P.m₂ ^ 2 * P.ℓ₂ ^ 4 * ((μ - (2 - √2) * P.g / P.ℓ₂) * (μ - (2 + √2) * P.g / P.ℓ₂)) := by
    field_simp
    linear_combination P.g ^ 2 * h2
  rw [e]
  simp [hℓ₂, hm₂, sub_eq_zero]

/-- For equal masses and equal lengths, the slower normal mode, `μ = (2 - √2) g / ℓ`, has the
amplitude `(1, √2)`: the two bobs swing in the same direction, the lower one with the larger
angle. -/
lemma stiffnessMatrix_mulVec_inPhase (hm : P.m₁ = P.m₂) (hℓ : P.ℓ₁ = P.ℓ₂) :
    stiffnessMatrix P *ᵥ ![1, √2] =
      ((2 - √2) * P.g / P.ℓ₂) • (massMatrix P 0 *ᵥ ![1, √2]) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [stiffnessMatrix, massMatrix, mulVec, dotProduct, Fin.sum_univ_two, hm, hℓ] <;>
    field_simp <;> linear_combination P.m₂ * P.g * P.ℓ₂ * h2

/-- For equal masses and equal lengths, the faster normal mode, `μ = (2 + √2) g / ℓ`, has the
amplitude `(1, -√2)`: the two bobs swing in opposite directions. -/
lemma stiffnessMatrix_mulVec_antiPhase (hm : P.m₁ = P.m₂) (hℓ : P.ℓ₁ = P.ℓ₂) :
    stiffnessMatrix P *ᵥ ![1, -√2] =
      ((2 + √2) * P.g / P.ℓ₂) • (massMatrix P 0 *ᵥ ![1, -√2]) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [stiffnessMatrix, massMatrix, mulVec, dotProduct, Fin.sum_univ_two, hm, hℓ] <;>
    field_simp <;> linear_combination P.m₂ * P.g * P.ℓ₂ * h2

end CoplanarDoublePendulum

end ClassicalMechanics
