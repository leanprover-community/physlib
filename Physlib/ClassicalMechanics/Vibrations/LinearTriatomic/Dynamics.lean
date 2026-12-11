/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.ClassicalMechanics.Vibrations.LinearTriatomic.Trajectory
public import Physlib.ClassicalMechanics.EulerLagrange
public import Physlib.Mathematics.Calculus.Gradient
/-!

# Dynamics of the linear triatomic molecule

## i. Overview

The Lagrangian of the linear triatomic molecule moving along its axis is
`L = ½ (m ẋ₁² + M ẋ₂² + m ẋ₃²) - ½ k ((x₁ - x₂)² + (x₃ - x₂)²)`, where `(x₁, x₂, x₃)` are the
displacements of the atoms from equilibrium. The forces are minus the gradient of the potential
energy, `F₁ = -k (x₁ - x₂)`, `F₂ = -k (2 x₂ - x₁ - x₃)` and `F₃ = -k (x₃ - x₂)`, and the gradient
of the Lagrangian in the velocities is the momentum. The equations of motion are the
Euler-Lagrange equations, which for a smooth trajectory are Newton's second law `mᵢ ẍᵢ = Fᵢ`
for each atom.

## ii. Key results

- `LinearTriatomic.lagrangian` : the kinetic energy minus the potential energy.
- `LinearTriatomic.force` : the forces the bonds exert on the atoms, minus the gradient of the
  potential energy; `LinearTriatomic.force_eq` gives them explicitly.
- `LinearTriatomic.EquationOfMotion` : the Euler-Lagrange equations of the Lagrangian.
- `LinearTriatomic.equationOfMotion_iff_newtons_2nd_law` : for a smooth trajectory, the equations
  of motion are Newton's second law for each atom.

## iii. Table of contents

- A. The masses
- B. Energies and the Lagrangian
  - B.1. The kinetic energy
  - B.2. The potential energy
  - B.3. The Lagrangian
- C. Momentum and force
  - C.1. The momentum
  - C.2. The force
  - C.3. The momentum as the gradient of the kinetic energy
  - C.4. The force from the gradient of the potential energy
  - C.5. The gradients of the Lagrangian
- D. The equations of motion
  - D.1. The Euler-Lagrange equations
  - D.2. The Euler-Lagrange operator for a smooth trajectory
  - D.3. Newton's second law

## iv. References

* Landau and Lifshitz, Mechanics, page 72, Section 24, Problem 1. [ref: landau_mechanics]
* Goldstein, Poole and Safko, Classical Mechanics, 3rd edition, Section 6.4 (Free Vibrations of a
  Linear Triatomic Molecule). [ref: goldstein_classicalmechanics]

-/

@[expose] public section

namespace ClassicalMechanics

namespace LinearTriatomic

open Time

/-!

## A. The masses

-/

variable (S : LinearTriatomic)

/-- The masses `(m, M, m)` of the three atoms. -/
def mass : Fin 3 → ℝ := ![S.m, S.M, S.m]

/-!

## B. Energies and the Lagrangian

### B.1. The kinetic energy

-/

/-- The kinetic energy `½ (m v₁² + M v₂² + m v₃²)` of the atoms moving with velocities
  `v = (v₁, v₂, v₃)`. -/
noncomputable def kineticEnergy (v : Displacement) : ℝ :=
  1 / 2 * (S.mass 0 * (v 0 * v 0) + S.mass 1 * (v 1 * v 1) + S.mass 2 * (v 2 * v 2))

/-!

### B.2. The potential energy

-/

/-- The potential energy `½ k ((x₁ - x₂)² + (x₃ - x₂)²)` stored in the two bonds when the atoms
  are displaced by `x = (x₁, x₂, x₃)`. -/
noncomputable def potentialEnergy (x : Displacement) : ℝ :=
  1 / 2 * S.k * ((x 0 - x 1) * (x 0 - x 1) + (x 2 - x 1) * (x 2 - x 1))

/-!

### B.3. The Lagrangian

-/

set_option linter.unusedVariables false in
/-- The Lagrangian of the molecule, the kinetic energy minus the potential energy, as a function
  of time, displacements and velocities. -/
@[nolint unusedArguments]
noncomputable def lagrangian (t : Time) (x v : Displacement) : ℝ :=
  S.kineticEnergy v - S.potentialEnergy x

/-!

## C. Momentum and force

### C.1. The momentum

-/

/-- The momenta `(m v₁, M v₂, m v₃)` of the atoms moving with velocities `v`. -/
noncomputable def momentum (v : Displacement) : Displacement :=
  !₂[S.mass 0 * v 0, S.mass 1 * v 1, S.mass 2 * v 2]

/-!

### C.2. The force

-/

/-- The forces the two bonds exert on the atoms at the displacements `x`, defined as minus the
  gradient of the potential energy. -/
noncomputable def force (x : Displacement) : Displacement :=
  - gradient S.potentialEnergy x

/-!

### C.3. The momentum as the gradient of the kinetic energy

-/

/-- The gradient of the kinetic energy is the momentum. -/
lemma hasGradientAt_kineticEnergy (v : Displacement) :
    HasGradientAt S.kineticEnergy (S.momentum v) v := by
  have hc (i : Fin 3) := hasGradientAt_coord i v
  have h : HasGradientAt S.kineticEnergy _ v := (((((hc 0).mul (hc 0)).const_mul (S.mass 0)).add
    (((hc 1).mul (hc 1)).const_mul (S.mass 1))).add
    (((hc 2).mul (hc 2)).const_mul (S.mass 2))).const_mul (1 / 2)
  convert h using 1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [momentum] <;> ring

/-!

### C.4. The force from the gradient of the potential energy

-/

/-- The gradient of the potential energy is `k (x₁ - x₂, 2 x₂ - x₁ - x₃, x₃ - x₂)`. -/
lemma hasGradientAt_potentialEnergy (x : Displacement) :
    HasGradientAt S.potentialEnergy
      !₂[S.k * (x 0 - x 1), S.k * (2 * x 1 - x 0 - x 2), S.k * (x 2 - x 1)] x := by
  have hc (i : Fin 3) := hasGradientAt_coord i x
  have h : HasGradientAt S.potentialEnergy _ x := ((((hc 0).sub (hc 1)).mul ((hc 0).sub (hc 1))).add
    (((hc 2).sub (hc 1)).mul ((hc 2).sub (hc 1)))).const_mul (1 / 2 * S.k)
  convert h using 1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp <;> ring

/-- The forces are `F₁ = -k (x₁ - x₂)`, `F₂ = -k (2 x₂ - x₁ - x₃)` and `F₃ = -k (x₃ - x₂)`. -/
lemma force_eq (x : Displacement) :
    S.force x = !₂[-S.k * (x 0 - x 1), -S.k * (2 * x 1 - x 0 - x 2), -S.k * (x 2 - x 1)] := by
  rw [force, (S.hasGradientAt_potentialEnergy x).gradient]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp

/-- The forces are linear in the displacements: scaling every displacement by `c` scales every
  force by `c`. -/
lemma force_smul (c : ℝ) (x : Displacement) : S.force (c • x) = c • S.force x := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [force_eq] <;> ring

/-!

### C.5. The gradients of the Lagrangian

-/

/-- The gradient of the Lagrangian in the displacements is the force. -/
lemma gradient_lagrangian_position_eq (t : Time) (x v : Displacement) :
    gradient (fun y => S.lagrangian t y v) x = S.force x := by
  have h : (fun y => S.lagrangian t y v) =
      fun y => (-1) * S.potentialEnergy y + S.kineticEnergy v := by
    funext y; simp [lagrangian]; ring
  rw [h, gradient_add_const, ((S.hasGradientAt_potentialEnergy x).const_mul (-1)).gradient,
    force, (S.hasGradientAt_potentialEnergy x).gradient, neg_one_smul]

/-- The gradient of the Lagrangian in the velocities is the momentum. -/
lemma gradient_lagrangian_velocity_eq (t : Time) (x v : Displacement) :
    gradient (fun w => S.lagrangian t x w) v = S.momentum v := by
  have h : (fun w => S.lagrangian t x w) = fun w => S.kineticEnergy w + -S.potentialEnergy x := by
    funext w; simp [lagrangian, sub_eq_add_neg]
  rw [h, gradient_add_const, (S.hasGradientAt_kineticEnergy v).gradient]

/-!

## D. The equations of motion

### D.1. The Euler-Lagrange equations

-/

/-- The equations of motion of the molecule along its axis: the Euler-Lagrange equations of its
  Lagrangian, for the coordinate curve of the trajectory. -/
def EquationOfMotion (γ : Trajectory) : Prop :=
  eulerLagrangeOp S.lagrangian (Trajectory.coord γ) = 0

/-!

### D.2. The Euler-Lagrange operator for a smooth trajectory

-/

open scoped ContDiff in
/-- For a smooth trajectory, the Euler-Lagrange operator is the force minus the rate of change of
  momentum, component by component `Fᵢ - mᵢ ẍᵢ`. -/
lemma eulerLagrangeOp_apply (γ : Trajectory) (hγ : ContDiff ℝ ∞ (Trajectory.coord γ))
    (t : Time) (i : Fin 3) :
    eulerLagrangeOp S.lagrangian (Trajectory.coord γ) t i =
      S.force (Trajectory.coord γ t) i - S.mass i * Trajectory.acceleration γ t i := by
  have hv : Differentiable ℝ (∂ₜ (Trajectory.coord γ)) := deriv_differentiable_of_contDiff _ hγ
  have hp : Differentiable ℝ (fun t' => S.momentum (∂ₜ (Trajectory.coord γ) t')) := by
    apply differentiable_euclid
    intro j
    fin_cases j <;> simp [momentum] <;> fun_prop
  rw [eulerLagrangeOp, PiLp.sub_apply, gradient_lagrangian_position_eq]
  simp only [gradient_lagrangian_velocity_eq]
  rw [← deriv_euclid hp, Trajectory.acceleration, ← deriv_euclid hv]
  congr 1
  have h : (fun t' => S.momentum (∂ₜ (Trajectory.coord γ) t') i) =
      fun t' => ∂ₜ (Trajectory.coord γ) t' i * S.mass i := by
    funext t'
    fin_cases i <;> simp [momentum, mul_comm]
  rw [h, deriv_mul_const _ _ (by fun_prop), mul_comm]

/-!

### D.3. Newton's second law

-/

open scoped ContDiff in
/-- For a smooth trajectory, the equations of motion are Newton's second law `mᵢ ẍᵢ = Fᵢ` for
  each atom. -/
lemma equationOfMotion_iff_newtons_2nd_law (γ : Trajectory)
    (hγ : ContDiff ℝ ∞ (Trajectory.coord γ)) :
    S.EquationOfMotion γ ↔
      ∀ t i, S.mass i * Trajectory.acceleration γ t i = S.force (Trajectory.coord γ t) i := by
  simp only [EquationOfMotion, funext_iff, Pi.zero_apply, PiLp.ext_iff, PiLp.zero_apply,
    S.eulerLagrangeOp_apply γ hγ, sub_eq_zero]
  exact forall₂_congr fun _ _ => eq_comm

end LinearTriatomic

end ClassicalMechanics
