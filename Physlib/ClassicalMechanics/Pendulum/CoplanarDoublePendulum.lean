/-
Copyright (c) 2025 Shlok Vaibhav Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shlok Vaibhav Singh
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Geometric.PhysicalSpace
/-!
# Coplanar double pendulum

We derive the positions, velocities and gravitational potential energy of two bobs swinging in
a vertical plane.

## i. Overview

The first string hangs from a fixed pivot and the second starts at the first bob. We measure
both angles from the downward vertical, so each string contributes the displacement of a
simple pendulum. Subtracting the first bob's position from the second recovers the displacement
along the second string. Its time derivative gives the relative velocity of the bobs. The heights
of the two bobs give the gravitational potential energy, which is lowest when both strings point
straight down.

## ii. Key results

- `ConfigurationSpace.toSpace` gives the two positions subject to the string length constraints.
- `ConfigurationSpace.toSpace_injective` shows that they determine the configuration when both
  strings have nonzero length.
- `ConfigurationSpace.potentialEnergy_eq` writes the potential energy in terms of the cosines of
  the two angles.
- `ConfigurationSpace.potentialEnergy_eq_hanging_iff` shows that for positive string lengths the
  hanging configuration is the unique minimum of the potential energy.
- `deriv_spaceTrajectory_fst` and `deriv_spaceTrajectory_snd` give the two velocities.
- `velocity_eq_of_snd_angularVelocity_eq_zero` shows that the two bobs move with the same
  velocity when the second string is momentarily not rotating.
- `norm_sq_deriv_spaceTrajectory_fst` and `norm_sq_deriv_spaceTrajectory_snd` give the squares of
  the two speeds.
- `kineticEnergy_eq` writes the kinetic energy in terms of the two angles and angular
  velocities.
- `lagrangian_eq_kineticEnergy_sub_potentialEnergy` identifies the Lagrangian in the chart of
  the two angles with the kinetic minus the potential energy along a motion.
- `gradient_lagrangian_velocity_eq` and `gradient_lagrangian_position_eq` give the generalized
  momenta and forces, the two gradients entering the Euler–Lagrange equations.
- `EquationOfMotion` is the Euler–Lagrange equations of the Lagrangian, and
  `equationOfMotion_iff_gradLagrangian_eq_zero` identifies them with the stationarity of the
  action for a smooth motion.
- `equationOfMotion_iff` writes the equations of motion out as two coupled second-order
  equations for the angles.
- `massMatrix` is the matrix of the kinetic term, and `posDef_massMatrix` shows it is positive
  definite.
- `LinearizedEquationOfMotion` is the linearization `M q̈ + K q = 0` about the hanging
  configuration, and `linearizedEquationOfMotion_cos_mul_smul_iff` characterizes its normal
  modes.
- `exists_normalMode_iff` gives the angular frequencies of the normal modes as the roots of the
  characteristic polynomial.
- `exists_normalMode_iff_of_eq` finds the frequencies `ω ^ 2 = (2 ∓ √2) g / ℓ` for equal masses
  and equal lengths.
- `linearizedEquationOfMotion_inPhase` and `linearizedEquationOfMotion_antiPhase` give the two
  mode shapes `(1, ±√2)` in that case.

## iii. Table of contents

- A. Configuration space
- B. Gravitational potential energy
- C. Velocities of the two bobs
- D. The Lagrangian
- E. The equations of motion
- F. The mass matrix
- G. Small oscillations about the hanging configuration

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §5, Problem 1 (`LnL_1.5.1`). [ref: landau_mechanics]
-/

@[expose] public section

noncomputable section

namespace ClassicalMechanics

/-- The fixed data of a coplanar double pendulum: the string lengths, the masses of the two
bobs and the gravitational acceleration. The masses and the gravitational acceleration are
positive. -/
structure CoplanarDoublePendulum where
  /-- Length of the string from the pivot to the first bob. -/
  ℓ₁ : ℝ
  /-- Length of the string from the first bob to the second bob. -/
  ℓ₂ : ℝ
  /-- Mass of the first bob. -/
  m₁ : ℝ
  /-- Mass of the second bob. -/
  m₂ : ℝ
  /-- The gravitational acceleration. -/
  g : ℝ
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
  g_pos : 0 < g

namespace CoplanarDoublePendulum

/-!
## A. Configuration space

With the pivot at the origin and the vertical axis pointing upwards, the positions of masses
$m_1$ and $m_2$ in terms of the string lengths $l_1$, $l_2$ and angles $\phi_1$, $\phi_2$ are
$$
\begin{aligned}
x_1 &= l_1\sin\phi_1\\
y_1 &= -l_1\cos\phi_1\\
x_2 &= l_1\sin\phi_1 + l_2\sin\phi_2\\
y_2 &= -l_1\cos\phi_1 - l_2\cos\phi_2
\end{aligned}
$$
-/

/-- The two string angles from the downward vertical, each taken modulo a full turn. -/
@[ext]
structure ConfigurationSpace where
  /-- The angle of the string attached to the pivot. -/
  φ₁ : SimplePendulum.ConfigurationSpace
  /-- The angle of the string attached to the first bob. -/
  φ₂ : SimplePendulum.ConfigurationSpace

namespace ConfigurationSpace

variable (P : CoplanarDoublePendulum)

/-- The positions of the two bobs of `P`, with the pivot at the origin. -/
def toSpace (q : ConfigurationSpace) : Space 2 × Space 2 :=
  let r₁ := q.φ₁.toSpace P.ℓ₁
  (r₁, r₁ + q.φ₂.toSpace P.ℓ₂)

/-- The first bob stays one string length from the pivot. -/
@[simp]
lemma norm_toSpace_fst (q : ConfigurationSpace) :
    ‖(toSpace P q).1‖ = |P.ℓ₁| :=
  q.φ₁.toSpace_norm P.ℓ₁

/-- The distance between the bobs is the length of the second string. -/
@[simp]
lemma norm_toSpace_snd_sub_fst (q : ConfigurationSpace) :
    ‖(toSpace P q).2 - (toSpace P q).1‖ = |P.ℓ₂| := by
  simp [toSpace]

/-- For nonzero string lengths, the two bob positions determine both string angles. -/
lemma toSpace_injective (h₁ : P.ℓ₁ ≠ 0) (h₂ : P.ℓ₂ ≠ 0) :
    Function.Injective (toSpace P) := by
  intro p q h
  refine ConfigurationSpace.ext
    (SimplePendulum.ConfigurationSpace.toSpace_injective h₁ (congrArg Prod.fst h))
    (SimplePendulum.ConfigurationSpace.toSpace_injective h₂ ?_)
  simpa [toSpace] using congrArg (fun r => r.2 - r.1) h

end ConfigurationSpace

/-!
## B. Gravitational potential energy

We take the pivot as the zero of height, so each bob contributes its mass times the
gravitational acceleration times its height. Both strings pointing straight down is the
lowest configuration. For positive string lengths it is the unique minimum of the potential
energy.
-/

namespace ConfigurationSpace

variable (P : CoplanarDoublePendulum)

/-- The gravitational potential energy of the two bobs, with the pivot at height zero. -/
def potentialEnergy (q : ConfigurationSpace) : ℝ :=
  P.m₁ * P.g * (toSpace P q).1 1 + P.m₂ * P.g * (toSpace P q).2 1

/-- The potential energy in terms of the cosines of the two angles. -/
lemma potentialEnergy_eq (q : ConfigurationSpace) :
    potentialEnergy P q =
      -((P.m₁ + P.m₂) * P.g * P.ℓ₁ * q.φ₁.cos + P.m₂ * P.g * P.ℓ₂ * q.φ₂.cos) := by
  simp only [potentialEnergy, toSpace, Space.add_apply,
    SimplePendulum.ConfigurationSpace.toSpace_apply_one]
  ring

/-- The configuration in which both strings point straight down. -/
def hanging : ConfigurationSpace :=
  ⟨SimplePendulum.ConfigurationSpace.ofAngle 0, SimplePendulum.ConfigurationSpace.ofAngle 0⟩

/-- The potential energy when both strings point straight down. -/
lemma potentialEnergy_hanging :
    potentialEnergy P hanging = -((P.m₁ + P.m₂) * P.g * P.ℓ₁ + P.m₂ * P.g * P.ℓ₂) := by
  simp [potentialEnergy_eq, hanging]

/-- For non-negative string lengths, no configuration has lower potential energy than the
hanging one. -/
lemma potentialEnergy_hanging_le (h₁ : 0 ≤ P.ℓ₁) (h₂ : 0 ≤ P.ℓ₂) (q : ConfigurationSpace) :
    potentialEnergy P hanging ≤ potentialEnergy P q := by
  have hc₁ := q.φ₁.cos_le_one
  have hc₂ := q.φ₂.cos_le_one
  have hm := add_pos P.m₁_pos P.m₂_pos
  rw [potentialEnergy_hanging, potentialEnergy_eq]
  nlinarith [mul_nonneg (mul_nonneg hm.le P.g_pos.le) h₁,
    mul_nonneg (mul_nonneg P.m₂_pos.le P.g_pos.le) h₂,
    mul_le_mul_of_nonneg_left hc₁ (mul_nonneg (mul_nonneg hm.le P.g_pos.le) h₁),
    mul_le_mul_of_nonneg_left hc₂ (mul_nonneg (mul_nonneg P.m₂_pos.le P.g_pos.le) h₂)]

/-- For positive string lengths, the hanging configuration is the only one with the minimal
potential energy. -/
lemma potentialEnergy_eq_hanging_iff (h₁ : 0 < P.ℓ₁) (h₂ : 0 < P.ℓ₂) (q : ConfigurationSpace) :
    potentialEnergy P q = potentialEnergy P hanging ↔ q = hanging := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hc₁ := q.φ₁.cos_le_one
  have hc₂ := q.φ₂.cos_le_one
  have a₁ : 0 < (P.m₁ + P.m₂) * P.g * P.ℓ₁ :=
    mul_pos (mul_pos (add_pos P.m₁_pos P.m₂_pos) P.g_pos) h₁
  have a₂ : 0 < P.m₂ * P.g * P.ℓ₂ := mul_pos (mul_pos P.m₂_pos P.g_pos) h₂
  rw [potentialEnergy_hanging, potentialEnergy_eq] at h
  -- Each cosine is at most one, so both must equal one.
  have e₁ : q.φ₁.cos = 1 := by nlinarith [mul_le_mul_of_nonneg_left hc₂ a₂.le]
  have e₂ : q.φ₂.cos = 1 := by nlinarith [mul_le_mul_of_nonneg_left hc₁ a₁.le]
  exact ConfigurationSpace.ext ((q.φ₁.cos_eq_one_iff).mp e₁) ((q.φ₂.cos_eq_one_iff).mp e₂)

end ConfigurationSpace

/-!
## C. Velocities of the two bobs

Each angle is given by a real-valued function of time, called a lift. The second string
starts at the moving first bob, so its rotation gives the velocity of the second bob
relative to the first. If the second angle is momentarily stationary, the two velocities
coincide. Squaring the velocities gives the speeds, and hence the kinetic energy.
-/

open Time SimplePendulum.Trajectory

variable (P : CoplanarDoublePendulum) (φ₁ φ₂ : Time → EuclideanSpace ℝ (Fin 1))

/-- The two positions along the motion described by the lifted angles `φ₁` and `φ₂`. -/
def spaceTrajectory (t : Time) : Space 2 × Space 2 :=
  ConfigurationSpace.toSpace P ⟨ofLift φ₁ t, ofLift φ₂ t⟩

/-- The first bob moves tangentially to the circle about the fixed pivot. -/
lemma deriv_spaceTrajectory_fst (h₁ : Differentiable ℝ φ₁) (t : Time) :
    ∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).1) t =
      !₂[P.ℓ₁ * Real.cos (φ₁ t 0) * (∂ₜ φ₁ t) 0, P.ℓ₁ * Real.sin (φ₁ t 0) * (∂ₜ φ₁ t) 0] :=
  deriv_toSpace_ofLift P.ℓ₁ φ₁ h₁ t

/-- The second bob's velocity is the first bob's velocity plus the tangential velocity
due to rotation of the second string. -/
lemma deriv_spaceTrajectory_snd (h₁ : Differentiable ℝ φ₁) (h₂ : Differentiable ℝ φ₂)
    (t : Time) :
    ∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).2) t =
      ∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).1) t +
        !₂[P.ℓ₂ * Real.cos (φ₂ t 0) * (∂ₜ φ₂ t) 0, P.ℓ₂ * Real.sin (φ₂ t 0) * (∂ₜ φ₂ t) 0] := by
  have hd₁ := differentiable_toSpace_ofLift P.ℓ₁ φ₁ h₁
  have hd₂ := differentiable_toSpace_ofLift P.ℓ₂ φ₂ h₂
  change ∂ₜᵥ (fun s => toSpace P.ℓ₁ (ofLift φ₁) s + toSpace P.ℓ₂ (ofLift φ₂) s) t =
    ∂ₜᵥ (toSpace P.ℓ₁ (ofLift φ₁)) t + _
  rw [← deriv_toSpace_ofLift P.ℓ₂ φ₂ h₂ t, derivVec_eq_deriv_vsub_zero (hd₁.fun_add hd₂),
    derivVec_eq_deriv_vsub_zero hd₁, derivVec_eq_deriv_vsub_zero hd₂,
    Time.deriv_add _ _ (hd₁ t) (hd₂ t)]
  ext i
  simp [Space.vsub_apply]

/-- When the second string has zero angular velocity, both bobs have the same velocity. -/
lemma velocity_eq_of_snd_angularVelocity_eq_zero (h₁ : Differentiable ℝ φ₁)
    (h₂ : Differentiable ℝ φ₂) (t : Time) (h : (∂ₜ φ₂ t) 0 = 0) :
    ∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).2) t =
      ∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).1) t := by
  rw [deriv_spaceTrajectory_snd P φ₁ φ₂ h₁ h₂ t]
  ext i
  fin_cases i <;> simp [h]

/-- The square of the speed of the first bob is `ℓ₁² φ̇₁²`. -/
lemma norm_sq_deriv_spaceTrajectory_fst (h₁ : Differentiable ℝ φ₁) (t : Time) :
    ‖∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).1) t‖ ^ 2 = P.ℓ₁ ^ 2 * ((∂ₜ φ₁ t) 0) ^ 2 := by
  rw [deriv_spaceTrajectory_fst P φ₁ φ₂ h₁ t, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination P.ℓ₁ ^ 2 * ((∂ₜ φ₁ t) 0) ^ 2 * Real.sin_sq_add_cos_sq (φ₁ t 0)

/-- The square of the speed of the second bob. The cross term comes from the motion of the
first bob, which carries the second string with it. -/
lemma norm_sq_deriv_spaceTrajectory_snd (h₁ : Differentiable ℝ φ₁) (h₂ : Differentiable ℝ φ₂)
    (t : Time) :
    ‖∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).2) t‖ ^ 2 =
      P.ℓ₁ ^ 2 * ((∂ₜ φ₁ t) 0) ^ 2 + P.ℓ₂ ^ 2 * ((∂ₜ φ₂ t) 0) ^ 2 +
        2 * P.ℓ₁ * P.ℓ₂ * (∂ₜ φ₁ t) 0 * (∂ₜ φ₂ t) 0 * Real.cos (φ₁ t 0 - φ₂ t 0) := by
  rw [deriv_spaceTrajectory_snd P φ₁ φ₂ h₁ h₂ t, deriv_spaceTrajectory_fst P φ₁ φ₂ h₁ t,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.cos_sub]
  simp only [Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination P.ℓ₁ ^ 2 * ((∂ₜ φ₁ t) 0) ^ 2 * Real.sin_sq_add_cos_sq (φ₁ t 0) +
    P.ℓ₂ ^ 2 * ((∂ₜ φ₂ t) 0) ^ 2 * Real.sin_sq_add_cos_sq (φ₂ t 0)

/-- The kinetic energy of the two bobs along the motion described by the lifted angles
`φ₁` and `φ₂`. -/
def kineticEnergy (t : Time) : ℝ :=
  1 / 2 * P.m₁ * ‖∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).1) t‖ ^ 2 +
    1 / 2 * P.m₂ * ‖∂ₜᵥ (fun s => (spaceTrajectory P φ₁ φ₂ s).2) t‖ ^ 2

/-- The kinetic energy in terms of the two angles and angular velocities. The first string
carries both bobs, so its angular velocity enters with the total mass. -/
lemma kineticEnergy_eq (h₁ : Differentiable ℝ φ₁) (h₂ : Differentiable ℝ φ₂) (t : Time) :
    kineticEnergy P φ₁ φ₂ t =
      1 / 2 * (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * ((∂ₜ φ₁ t) 0) ^ 2 +
        1 / 2 * P.m₂ * P.ℓ₂ ^ 2 * ((∂ₜ φ₂ t) 0) ^ 2 +
        P.m₂ * P.ℓ₁ * P.ℓ₂ * (∂ₜ φ₁ t) 0 * (∂ₜ φ₂ t) 0 * Real.cos (φ₁ t 0 - φ₂ t 0) := by
  rw [kineticEnergy, norm_sq_deriv_spaceTrajectory_fst P φ₁ φ₂ h₁ t,
    norm_sq_deriv_spaceTrajectory_snd P φ₁ φ₂ h₁ h₂ t]
  ring

/-- The kinetic energy is non-negative. -/
lemma kineticEnergy_nonneg (t : Time) : 0 ≤ kineticEnergy P φ₁ φ₂ t := by
  have := P.m₁_pos
  have := P.m₂_pos
  unfold kineticEnergy
  positivity

/-!
## D. The Lagrangian

The Lagrangian is the kinetic energy minus the potential energy. In the chart of the two
angles it is a function of the angles `x` and the angular velocities `v`:
$$
L = \tfrac{1}{2}(m_1 + m_2)\ell_1^2\dot{\phi}_1^2 + \tfrac{1}{2}m_2 \ell_2^2\dot{\phi}_2^2
  + m_2 \ell_1 \ell_2\dot{\phi}_1\dot{\phi}_2\cos(\phi_1 - \phi_2)
  + (m_1 + m_2)g \ell_1\cos\phi_1 + m_2 g \ell_2\cos\phi_2.
$$
Along a motion it agrees with `kineticEnergy` minus `potentialEnergy`.
Its gradients in the angular velocities and in the angles are the generalized momenta and
forces.
-/

set_option linter.unusedVariables false in
/-- The Lagrangian of the double pendulum in the chart of the two angles. The coordinates
`x 0`, `x 1` are the two angles and `v 0`, `v 1` the two angular velocities. It does not
depend on the time. -/
@[nolint unusedArguments]
def lagrangian (t : Time) (x v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * v 0 ^ 2 + 1 / 2 * P.m₂ * P.ℓ₂ ^ 2 * v 1 ^ 2 +
    P.m₂ * P.ℓ₁ * P.ℓ₂ * v 0 * v 1 * Real.cos (x 0 - x 1) +
    (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (x 0) + P.m₂ * P.g * P.ℓ₂ * Real.cos (x 1)

/-- The potential energy along the motion described by the lifted angles. -/
lemma potentialEnergy_ofLift (t : Time) :
    ConfigurationSpace.potentialEnergy P ⟨ofLift φ₁ t, ofLift φ₂ t⟩ =
      -((P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (φ₁ t 0) +
        P.m₂ * P.g * P.ℓ₂ * Real.cos (φ₂ t 0)) := by
  simp [ConfigurationSpace.potentialEnergy_eq, ofLift_apply]

/-- Along a motion, the Lagrangian evaluated at the angles and angular velocities is the
kinetic energy minus the potential energy of the two bobs. -/
lemma lagrangian_eq_kineticEnergy_sub_potentialEnergy (h₁ : Differentiable ℝ φ₁)
    (h₂ : Differentiable ℝ φ₂) (t : Time) :
    lagrangian P t !₂[φ₁ t 0, φ₂ t 0] !₂[(∂ₜ φ₁ t) 0, (∂ₜ φ₂ t) 0] =
      kineticEnergy P φ₁ φ₂ t -
        ConfigurationSpace.potentialEnergy P ⟨ofLift φ₁ t, ofLift φ₂ t⟩ := by
  rw [kineticEnergy_eq P φ₁ φ₂ h₁ h₂ t, potentialEnergy_ofLift]
  simp only [lagrangian, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The gradient of the Lagrangian in the angular velocities: the generalized momenta
conjugate to the two angles. Each momentum picks up a term from the other angular velocity,
coupled through `cos (x 0 - x 1)`. -/
lemma gradient_lagrangian_velocity_eq (t : Time) (x v : EuclideanSpace ℝ (Fin 2)) :
    gradient (lagrangian P t x) v =
      !₂[(P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * v 0 + P.m₂ * P.ℓ₁ * P.ℓ₂ * v 1 * Real.cos (x 0 - x 1),
        P.m₂ * P.ℓ₂ ^ 2 * v 1 + P.m₂ * P.ℓ₁ * P.ℓ₂ * v 0 * Real.cos (x 0 - x 1)] := by
  set c := Real.cos (x 0 - x 1)
  have hL : lagrangian P t x = fun w =>
      1 / 2 * (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * (w 0 * w 0) + 1 / 2 * P.m₂ * P.ℓ₂ ^ 2 * (w 1 * w 1) +
        P.m₂ * P.ℓ₁ * P.ℓ₂ * c * (w 0 * w 1) +
        ((P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (x 0) + P.m₂ * P.g * P.ℓ₂ * Real.cos (x 1)) := by
    funext w
    simp only [lagrangian, c]
    ring
  have h₀ := hasGradientAt_coord (0 : Fin 2) v
  have h₁ := hasGradientAt_coord (1 : Fin 2) v
  rw [hL, (((((h₀.mul h₀).const_mul _).add ((h₁.mul h₁).const_mul _)).add
    ((h₀.mul h₁).const_mul _)).add (hasGradientAt_const _ _)).gradient]
  ext i
  fin_cases i <;> simp <;> ring

/-- The gradient of the Lagrangian in the angles: the generalized forces. Besides the
gravitational torques, each angle feels the coupling term through `sin (x 0 - x 1)`. -/
lemma gradient_lagrangian_position_eq (t : Time) (x v : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y => lagrangian P t y v) x =
      !₂[-(P.m₂ * P.ℓ₁ * P.ℓ₂ * v 0 * v 1 * Real.sin (x 0 - x 1)) -
          (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.sin (x 0),
        P.m₂ * P.ℓ₁ * P.ℓ₂ * v 0 * v 1 * Real.sin (x 0 - x 1) -
          P.m₂ * P.g * P.ℓ₂ * Real.sin (x 1)] := by
  have hL : (fun y => lagrangian P t y v) = fun y =>
      P.m₂ * P.ℓ₁ * P.ℓ₂ * v 0 * v 1 * Real.cos (y 0 - y 1) +
        (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (y 0) + P.m₂ * P.g * P.ℓ₂ * Real.cos (y 1) +
        (1 / 2 * (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * v 0 ^ 2 + 1 / 2 * P.m₂ * P.ℓ₂ ^ 2 * v 1 ^ 2) := by
    funext y
    simp only [lagrangian]
    ring
  have h₀ := hasGradientAt_coord (0 : Fin 2) x
  have h₁ := hasGradientAt_coord (1 : Fin 2) x
  have hd := (Real.hasDerivAt_cos (x 0 - x 1)).comp_hasGradientAt (h₀.sub h₁)
  have hc₀ := (Real.hasDerivAt_cos (x 0)).comp_hasGradientAt h₀
  have hc₁ := (Real.hasDerivAt_cos (x 1)).comp_hasGradientAt h₁
  rw [hL, ((((hd.const_mul _).add (hc₀.const_mul _)).add (hc₁.const_mul _)).add
    (hasGradientAt_const _ _)).gradient]
  ext i
  fin_cases i <;> simp <;> ring

/-!
## E. The equations of motion

The equations of motion are the Euler–Lagrange equations of `lagrangian` in the chart of the
two angles. For a smooth motion they say that the action is stationary.
-/

section

open scoped ContDiff

/-- The Lagrangian is a smooth function of the time, the angles and the angular velocities
jointly. -/
@[fun_prop]
lemma contDiff_lagrangian (n : WithTop ℕ∞) : ContDiff ℝ n ↿(lagrangian P) := by
  have h : ↿(lagrangian P) = fun p : Time × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      1 / 2 * (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * p.2.2 0 ^ 2 + 1 / 2 * P.m₂ * P.ℓ₂ ^ 2 * p.2.2 1 ^ 2 +
        P.m₂ * P.ℓ₁ * P.ℓ₂ * p.2.2 0 * p.2.2 1 * Real.cos (p.2.1 0 - p.2.1 1) +
        (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (p.2.1 0) +
        P.m₂ * P.g * P.ℓ₂ * Real.cos (p.2.1 1) := rfl
  rw [h]
  fun_prop

/-- The variational derivative of the action, the time integral of the Lagrangian along a
motion `q` in the chart of the two angles. -/
noncomputable def gradLagrangian (q : Time → EuclideanSpace ℝ (Fin 2)) :
    Time → EuclideanSpace ℝ (Fin 2) :=
  (δ (q' := q), ∫ t, lagrangian P t (q' t) (fderiv ℝ q' t 1))

/-- For a smooth motion the variational derivative of the action is the Euler–Lagrange
operator of the Lagrangian. -/
lemma gradLagrangian_eq_eulerLagrangeOp (q : Time → EuclideanSpace ℝ (Fin 2))
    (hq : ContDiff ℝ ∞ q) : gradLagrangian P q = eulerLagrangeOp (lagrangian P) q := by
  rw [gradLagrangian, euler_lagrange_varGradient _ _ hq (contDiff_lagrangian P _)]

/-- The equations of motion of the double pendulum: the Euler–Lagrange operator of its
Lagrangian vanishes at every time along the motion `q` of the two angles. -/
def EquationOfMotion (q : Time → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t, eulerLagrangeOp (lagrangian P) q t = 0

/-- The Euler–Lagrange operator is the generalized force minus the rate of change of the
generalized momentum. -/
lemma eulerLagrangeOp_lagrangian_eq (q : Time → EuclideanSpace ℝ (Fin 2)) (t : Time) :
    eulerLagrangeOp (lagrangian P) q t =
      !₂[-(P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q t 0 * ∂ₜ q t 1 * Real.sin (q t 0 - q t 1)) -
          (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.sin (q t 0),
        P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q t 0 * ∂ₜ q t 1 * Real.sin (q t 0 - q t 1) -
          P.m₂ * P.g * P.ℓ₂ * Real.sin (q t 1)] -
      ∂ₜ (fun s => !₂[(P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * ∂ₜ q s 0 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q s 1 * Real.cos (q s 0 - q s 1),
        P.m₂ * P.ℓ₂ ^ 2 * ∂ₜ q s 1 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q s 0 * Real.cos (q s 0 - q s 1)]) t := by
  simp only [eulerLagrangeOp_eq, gradient_lagrangian_position_eq,
    gradient_lagrangian_velocity_eq]

/-- A smooth motion satisfies the equations of motion exactly when the action is stationary. -/
lemma equationOfMotion_iff_gradLagrangian_eq_zero (q : Time → EuclideanSpace ℝ (Fin 2))
    (hq : ContDiff ℝ ∞ q) : EquationOfMotion P q ↔ gradLagrangian P q = 0 := by
  rw [gradLagrangian_eq_eulerLagrangeOp P q hq, EquationOfMotion, funext_iff]
  rfl

/-- The time derivative of a generalized momentum of the double pendulum. Each momentum is a
multiple of one angular velocity plus a multiple of an angular velocity times
`cos (q 0 - q 1)`, and differentiating the cosine brings in the difference of the angular
velocities. -/
lemma deriv_momentum (q : Time → EuclideanSpace ℝ (Fin 2)) (hq : Differentiable ℝ q)
    (hv : Differentiable ℝ (∂ₜ q)) (A C : ℝ) (i j : Fin 2) (t : Time) :
    ∂ₜ (fun s => A * ∂ₜ q s i + C * ∂ₜ q s j * Real.cos (q s 0 - q s 1)) t =
      A * ∂ₜ (∂ₜ q) t i + C * ∂ₜ (∂ₜ q) t j * Real.cos (q t 0 - q t 1) -
        C * ∂ₜ q t j * Real.sin (q t 0 - q t 1) * (∂ₜ q t 0 - ∂ₜ q t 1) := by
  have e : ∀ (f : Time → EuclideanSpace ℝ (Fin 2)) (i : Fin 2), Differentiable ℝ f →
      fderiv ℝ (fun s => f s i) t 1 = ∂ₜ f t i := fun f i hf => by
    rw [← Time.deriv_eq, Time.deriv_euclid hf]
  rw [Time.deriv_eq]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_const_mul, fderiv_fun_mul, fderiv_cos,
    fderiv_fun_sub]
  simp [e _ _ hq, e _ _ hv]
  ring

/-- For a motion that is twice differentiable, the Euler–Lagrange operator in terms of the
angles, the angular velocities and the angular accelerations. -/
lemma eulerLagrangeOp_lagrangian_eq_of_differentiable (q : Time → EuclideanSpace ℝ (Fin 2))
    (hq : Differentiable ℝ q) (hv : Differentiable ℝ (∂ₜ q)) (t : Time) :
    eulerLagrangeOp (lagrangian P) q t =
      -!₂[(P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * ∂ₜ (∂ₜ q) t 0 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ (∂ₜ q) t 1 * Real.cos (q t 0 - q t 1) +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q t 1 ^ 2 * Real.sin (q t 0 - q t 1) +
          (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.sin (q t 0),
        P.m₂ * P.ℓ₂ ^ 2 * ∂ₜ (∂ₜ q) t 1 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ (∂ₜ q) t 0 * Real.cos (q t 0 - q t 1) -
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q t 0 ^ 2 * Real.sin (q t 0 - q t 1) +
          P.m₂ * P.g * P.ℓ₂ * Real.sin (q t 1)] := by
  have hc : Differentiable ℝ fun s => Real.cos (q s 0 - q s 1) := by fun_prop
  rw [eulerLagrangeOp_lagrangian_eq, Time.deriv_toLp_two (by fun_prop) (by fun_prop),
    deriv_momentum q hq hv, deriv_momentum q hq hv]
  ext i
  fin_cases i <;> simp <;> ring

/-- The equations of motion of the double pendulum written out: two coupled second-order
equations for the angles, for a motion that is twice differentiable. -/
lemma equationOfMotion_iff (q : Time → EuclideanSpace ℝ (Fin 2))
    (hq : Differentiable ℝ q) (hv : Differentiable ℝ (∂ₜ q)) :
    EquationOfMotion P q ↔ ∀ t,
      (P.m₁ + P.m₂) * P.ℓ₁ ^ 2 * ∂ₜ (∂ₜ q) t 0 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ (∂ₜ q) t 1 * Real.cos (q t 0 - q t 1) +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q t 1 ^ 2 * Real.sin (q t 0 - q t 1) +
          (P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.sin (q t 0) = 0 ∧
        P.m₂ * P.ℓ₂ ^ 2 * ∂ₜ (∂ₜ q) t 1 +
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ (∂ₜ q) t 0 * Real.cos (q t 0 - q t 1) -
          P.m₂ * P.ℓ₁ * P.ℓ₂ * ∂ₜ q t 0 ^ 2 * Real.sin (q t 0 - q t 1) +
          P.m₂ * P.g * P.ℓ₂ * Real.sin (q t 1) = 0 := by
  refine forall_congr' fun t => ?_
  rw [eulerLagrangeOp_lagrangian_eq_of_differentiable P q hq hv, neg_eq_zero]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨h₀, h₁⟩
    ext i
    fin_cases i <;> simp [h₀, h₁]

end

/-!
## F. The mass matrix

The kinetic term of the Lagrangian is a quadratic form in the angular velocities. Its matrix,
the mass matrix, depends on the angles through `cos (x 0 - x 1)`, and is positive definite as
long as both strings have nonzero length. Its value at the hanging configuration is the mass
matrix of the small oscillations.
-/

open Matrix

/-- The mass matrix of the double pendulum at the angles `x`: the matrix of the kinetic term of
the Lagrangian as a quadratic form in the angular velocities. -/
noncomputable def massMatrix (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(P.m₁ + P.m₂) * P.ℓ₁ ^ 2, P.m₂ * P.ℓ₁ * P.ℓ₂ * Real.cos (x 0 - x 1);
    P.m₂ * P.ℓ₁ * P.ℓ₂ * Real.cos (x 0 - x 1), P.m₂ * P.ℓ₂ ^ 2]

/-- The Lagrangian is half the mass matrix quadratic form in the angular velocities, minus the
potential energy. -/
lemma lagrangian_eq_massMatrix (t : Time) (x v : EuclideanSpace ℝ (Fin 2)) :
    lagrangian P t x v = 1 / 2 * (v.ofLp ⬝ᵥ massMatrix P x *ᵥ v.ofLp) +
      ((P.m₁ + P.m₂) * P.g * P.ℓ₁ * Real.cos (x 0) + P.m₂ * P.g * P.ℓ₂ * Real.cos (x 1)) := by
  simp [lagrangian, massMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The determinant of the mass matrix. -/
lemma det_massMatrix (x : EuclideanSpace ℝ (Fin 2)) :
    (massMatrix P x).det =
      P.m₂ * P.ℓ₁ ^ 2 * P.ℓ₂ ^ 2 * (P.m₁ + P.m₂ * Real.sin (x 0 - x 1) ^ 2) := by
  rw [massMatrix, Matrix.det_fin_two_of]
  linear_combination (-(P.m₂ ^ 2 * P.ℓ₁ ^ 2 * P.ℓ₂ ^ 2)) * Real.sin_sq_add_cos_sq (x 0 - x 1)

/-- The mass matrix is positive definite when both strings have nonzero length: every nonzero
angular velocity carries positive kinetic energy. -/
lemma posDef_massMatrix (h₁ : P.ℓ₁ ≠ 0) (h₂ : P.ℓ₂ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    (massMatrix P x).PosDef := by
  have hm₁ := P.m₁_pos
  have hm₂ := P.m₂_pos
  have hl₁ : 0 < P.ℓ₁ ^ 2 := by positivity
  have hl₂ : 0 < P.ℓ₂ ^ 2 := by positivity
  set c := Real.cos (x 0 - x 1)
  have hc : c ^ 2 ≤ 1 := Real.cos_sq_le_one _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [massMatrix]
  simp only [massMatrix, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Fin.isValue]
  -- The quadratic form is a sum of three nonnegative squares, the first positive unless
  -- `w 0 = 0`, and the last two together positive when `w 0 = 0` and `w 1 ≠ 0`.
  have h₃ : 0 ≤ P.m₂ * P.ℓ₂ ^ 2 * w 1 ^ 2 * (1 - c ^ 2) := by
    have := sub_nonneg.mpr hc
    positivity
  have key : 0 < P.m₁ * P.ℓ₁ ^ 2 * w 0 ^ 2 + P.m₂ * (P.ℓ₁ * w 0 + c * P.ℓ₂ * w 1) ^ 2 +
      P.m₂ * P.ℓ₂ ^ 2 * w 1 ^ 2 * (1 - c ^ 2) := by
    by_cases ha : w 0 = 0
    · have hb : w 1 ≠ 0 := fun hb => hw (by ext i; fin_cases i <;> simp [ha, hb])
      have : 0 < P.m₂ * P.ℓ₂ ^ 2 * w 1 ^ 2 := by positivity
      simp only [ha]
      nlinarith
    · have : 0 < P.m₁ * P.ℓ₁ ^ 2 * w 0 ^ 2 := by positivity
      have : 0 ≤ P.m₂ * (P.ℓ₁ * w 0 + c * P.ℓ₂ * w 1) ^ 2 := by positivity
      linarith
  linear_combination key

/-!
## G. Small oscillations about the hanging configuration

Near the hanging configuration `sin x ≈ x`, `cos x ≈ 1`, and the terms quadratic in the angular
velocities are negligible, so the equations of motion of `equationOfMotion_iff` become the
linear system `M q̈ + K q = 0`. Here `M` is the mass matrix at the hanging configuration and
`K` is the stiffness matrix, the Hessian of the potential energy there. A normal mode is a
motion `cos (ω t) • a` in which both angles oscillate in step with one angular frequency `ω`.
-/

/-- The mass matrix at the hanging configuration. -/
lemma massMatrix_zero : massMatrix P 0 =
    !![(P.m₁ + P.m₂) * P.ℓ₁ ^ 2, P.m₂ * P.ℓ₁ * P.ℓ₂; P.m₂ * P.ℓ₁ * P.ℓ₂, P.m₂ * P.ℓ₂ ^ 2] := by
  simp [massMatrix]

/-- The stiffness matrix of the double pendulum: the Hessian of the potential energy at the
hanging configuration. It is diagonal, because each angle enters the potential energy through
its own term. -/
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

/-- The equations of motion of the double pendulum linearized about the hanging configuration:
`M q̈ + K q = 0`, with `M` the mass matrix there and `K` the stiffness matrix. -/
def LinearizedEquationOfMotion (q : Time → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t, massMatrix P 0 *ᵥ (∂ₜ (∂ₜ q) t).ofLp + stiffnessMatrix P *ᵥ (q t).ofLp = 0

/-- A normal mode `cos (ω t) • a` solves the linearized equations of motion exactly when the
amplitude `a` lies in the kernel of `K - ω ^ 2 • M`. -/
lemma linearizedEquationOfMotion_cos_mul_smul_iff (ω : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    LinearizedEquationOfMotion P (fun s => Real.cos (ω * s.val) • a) ↔
      (stiffnessMatrix P - ω ^ 2 • massMatrix P 0) *ᵥ a.ofLp = 0 := by
  have hd : ∀ t, ∂ₜ (∂ₜ (fun s : Time => Real.cos (ω * s.val) • a)) t =
      (-ω ^ 2 * Real.cos (ω * t.val)) • a := by
    intro t
    have : ∂ₜ (fun s : Time => Real.cos (ω * s.val) • a) =
        fun s : Time => Real.sin (ω * s.val) • ((-ω) • a) := by
      funext s
      rw [Time.deriv_cos_mul_smul, smul_smul]
      ring_nf
    rw [this, Time.deriv_sin_mul_smul, smul_smul]
    ring_nf
  -- At each time the left side is `cos (ω t)` times `(K - ω ^ 2 • M) *ᵥ a`.
  have key : ∀ t : Time,
      massMatrix P 0 *ᵥ (∂ₜ (∂ₜ (fun s : Time => Real.cos (ω * s.val) • a)) t).ofLp +
        stiffnessMatrix P *ᵥ (Real.cos (ω * t.val) • a).ofLp =
      Real.cos (ω * t.val) • ((stiffnessMatrix P - ω ^ 2 • massMatrix P 0) *ᵥ a.ofLp) := by
    intro t
    rw [hd, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, mulVec_smul, sub_mulVec,
      smul_mulVec, smul_sub, smul_smul,
      show -ω ^ 2 * Real.cos (ω * t.val) = -(Real.cos (ω * t.val) * ω ^ 2) by ring, neg_smul]
    abel
  simp only [LinearizedEquationOfMotion, key]
  constructor
  · intro h
    simpa using h 0
  · intro h t
    simp [h]

/-- The characteristic polynomial of the small oscillations: the determinant of
`K - ω ^ 2 • M` as a quadratic polynomial in `ω ^ 2`. -/
lemma det_stiffnessMatrix_sub_smul_massMatrix (ω : ℝ) :
    (stiffnessMatrix P - ω ^ 2 • massMatrix P 0).det =
      P.m₁ * P.m₂ * P.ℓ₁ ^ 2 * P.ℓ₂ ^ 2 * ω ^ 4 -
        (P.m₁ + P.m₂) * P.m₂ * P.g * P.ℓ₁ * P.ℓ₂ * (P.ℓ₁ + P.ℓ₂) * ω ^ 2 +
        (P.m₁ + P.m₂) * P.m₂ * P.g ^ 2 * P.ℓ₁ * P.ℓ₂ := by
  rw [Matrix.det_fin_two]
  simp [stiffnessMatrix, massMatrix, diagonal]
  ring

/-- The angular frequencies of the normal modes: there is a normal mode `cos (ω t) • a` with a
nonzero amplitude exactly when `ω ^ 2` is a root of the characteristic polynomial. -/
lemma exists_normalMode_iff (ω : ℝ) :
    (∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧
        LinearizedEquationOfMotion P (fun s => Real.cos (ω * s.val) • a)) ↔
      P.m₁ * P.m₂ * P.ℓ₁ ^ 2 * P.ℓ₂ ^ 2 * ω ^ 4 -
        (P.m₁ + P.m₂) * P.m₂ * P.g * P.ℓ₁ * P.ℓ₂ * (P.ℓ₁ + P.ℓ₂) * ω ^ 2 +
        (P.m₁ + P.m₂) * P.m₂ * P.g ^ 2 * P.ℓ₁ * P.ℓ₂ = 0 := by
  simp only [linearizedEquationOfMotion_cos_mul_smul_iff]
  rw [← det_stiffnessMatrix_sub_smul_massMatrix, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a.ofLp, by simpa using ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨WithLp.toLp 2 a, by simpa using ha, h⟩

/-- For two equal masses on two strings of equal length `ℓ`, the normal modes have the angular
frequencies `ω ^ 2 = (2 ∓ √2) g / ℓ`. -/
lemma exists_normalMode_iff_of_eq (hm : P.m₁ = P.m₂) (hℓ : P.ℓ₁ = P.ℓ₂) (hℓ₂ : P.ℓ₂ ≠ 0)
    (ω : ℝ) :
    (∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧
        LinearizedEquationOfMotion P (fun s => Real.cos (ω * s.val) • a)) ↔
      ω ^ 2 = (2 - √2) * P.g / P.ℓ₂ ∨ ω ^ 2 = (2 + √2) * P.g / P.ℓ₂ := by
  rw [exists_normalMode_iff, hm, hℓ]
  have hm₂ := P.m₂_pos.ne'
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- The characteristic polynomial factors over the two roots `(2 ∓ √2) g / ℓ`.
  have e : P.m₂ * P.m₂ * P.ℓ₂ ^ 2 * P.ℓ₂ ^ 2 * ω ^ 4 -
        (P.m₂ + P.m₂) * P.m₂ * P.g * P.ℓ₂ * P.ℓ₂ * (P.ℓ₂ + P.ℓ₂) * ω ^ 2 +
        (P.m₂ + P.m₂) * P.m₂ * P.g ^ 2 * P.ℓ₂ * P.ℓ₂ =
      P.m₂ ^ 2 * P.ℓ₂ ^ 4 * ((ω ^ 2 - (2 - √2) * P.g / P.ℓ₂) *
        (ω ^ 2 - (2 + √2) * P.g / P.ℓ₂)) := by
    field_simp
    linear_combination P.g ^ 2 * h2
  rw [e]
  simp [hℓ₂, hm₂, sub_eq_zero]

/-- For equal masses and equal lengths, the slower normal mode, with `ω ^ 2 = (2 - √2) g / ℓ`,
has the amplitude `(1, √2)`: the two bobs swing in the same direction, the lower one with the
larger angle. -/
lemma linearizedEquationOfMotion_inPhase (hm : P.m₁ = P.m₂) (hℓ : P.ℓ₁ = P.ℓ₂) (ω : ℝ)
    (hω : ω ^ 2 = (2 - √2) * P.g / P.ℓ₂) :
    LinearizedEquationOfMotion P (fun s => Real.cos (ω * s.val) • !₂[1, √2]) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [linearizedEquationOfMotion_cos_mul_smul_iff, hω]
  ext i
  fin_cases i <;>
    simp [stiffnessMatrix, massMatrix_zero, mulVec, dotProduct, Fin.sum_univ_two, hm, hℓ] <;>
    field_simp <;> linear_combination P.m₂ * P.g * P.ℓ₂ * h2

/-- For equal masses and equal lengths, the faster normal mode, with `ω ^ 2 = (2 + √2) g / ℓ`,
has the amplitude `(1, -√2)`: the two bobs swing in opposite directions. -/
lemma linearizedEquationOfMotion_antiPhase (hm : P.m₁ = P.m₂) (hℓ : P.ℓ₁ = P.ℓ₂) (ω : ℝ)
    (hω : ω ^ 2 = (2 + √2) * P.g / P.ℓ₂) :
    LinearizedEquationOfMotion P (fun s => Real.cos (ω * s.val) • !₂[1, -√2]) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [linearizedEquationOfMotion_cos_mul_smul_iff, hω]
  ext i
  fin_cases i <;>
    simp [stiffnessMatrix, massMatrix_zero, mulVec, dotProduct, Fin.sum_univ_two, hm, hℓ] <;>
    field_simp <;> linear_combination P.m₂ * P.g * P.ℓ₂ * h2

end CoplanarDoublePendulum

end ClassicalMechanics

end
