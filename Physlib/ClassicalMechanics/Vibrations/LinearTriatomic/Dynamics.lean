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

Velocities, momenta and forces have their own types, each a structure with one real field per
atom. The Lagrangian is written in the global coordinate of the configuration space, as a
function of the coordinates of a configuration and of the velocities, so that the
Euler-Lagrange operator can be applied to it.

## ii. Key results

- `LinearTriatomic.Velocity`, `LinearTriatomic.Momentum`, `LinearTriatomic.Force` : the
  velocities, momenta and forces of the three atoms.
- `LinearTriatomic.lagrangian` : the kinetic energy minus the potential energy.
- `LinearTriatomic.force` : the forces the bonds exert on the atoms, minus the gradient of the
  potential energy; `LinearTriatomic.force_eq` gives them explicitly.
- `LinearTriatomic.EquationOfMotion` : the Euler-Lagrange equations of the Lagrangian.
- `LinearTriatomic.equationOfMotion_iff_newtons_2nd_law` : for a smooth trajectory, the equations
  of motion are Newton's second law for each atom.

## iii. Table of contents

- A. Velocities, momenta and forces
- B. The masses
- C. Energies and the Lagrangian
  - C.1. The kinetic energy
  - C.2. The potential energy
  - C.3. The Lagrangian
- D. Momentum and force
  - D.1. The momentum
  - D.2. The force
  - D.3. The momentum as the gradient of the kinetic energy
  - D.4. The force from the gradient of the potential energy
  - D.5. The gradients of the Lagrangian
- E. The equations of motion
  - E.1. The Euler-Lagrange equations
  - E.2. The Euler-Lagrange operator for a smooth trajectory
  - E.3. Newton's second law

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

## A. Velocities, momenta and forces

-/

/-- The velocities `(v₁, v₂, v₃)` of the three atoms along the axis of the molecule. -/
@[ext]
structure Velocity where
  /-- The velocity `v₁` of the first end atom. -/
  v₁ : ℝ
  /-- The velocity `v₂` of the central atom. -/
  v₂ : ℝ
  /-- The velocity `v₃` of the second end atom. -/
  v₃ : ℝ

/-- The velocities whose coordinates are `u`. -/
def Velocity.ofVal (u : EuclideanSpace ℝ (Fin 3)) : Velocity := ⟨u 0, u 1, u 2⟩

/-- The momenta `(p₁, p₂, p₃)` of the three atoms along the axis of the molecule. -/
@[ext]
structure Momentum where
  /-- The momentum `p₁` of the first end atom. -/
  p₁ : ℝ
  /-- The momentum `p₂` of the central atom. -/
  p₂ : ℝ
  /-- The momentum `p₃` of the second end atom. -/
  p₃ : ℝ

/-- The coordinates `(p₁, p₂, p₃)` of the momenta, as a point of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def Momentum.val (p : Momentum) : EuclideanSpace ℝ (Fin 3) := !₂[p.p₁, p.p₂, p.p₃]

/-- The forces `(F₁, F₂, F₃)` on the three atoms along the axis of the molecule. -/
@[ext]
structure Force where
  /-- The force `F₁` on the first end atom. -/
  F₁ : ℝ
  /-- The force `F₂` on the central atom. -/
  F₂ : ℝ
  /-- The force `F₃` on the second end atom. -/
  F₃ : ℝ

/-- The coordinates `(F₁, F₂, F₃)` of the forces, as a point of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def Force.val (F : Force) : EuclideanSpace ℝ (Fin 3) := !₂[F.F₁, F.F₂, F.F₃]

/-- The forces whose coordinates are `u`. -/
def Force.ofVal (u : EuclideanSpace ℝ (Fin 3)) : Force := ⟨u 0, u 1, u 2⟩

/-!

## B. The masses

-/

variable (S : LinearTriatomic)

/-- The masses `(m, M, m)` of the three atoms. -/
def mass : Fin 3 → ℝ := ![S.m, S.M, S.m]

/-!

## C. Energies and the Lagrangian

### C.1. The kinetic energy

-/

/-- The kinetic energy `½ (m v₁² + M v₂² + m v₃²)` of the atoms moving with velocities
  `v = (v₁, v₂, v₃)`. -/
noncomputable def kineticEnergy (v : Velocity) : ℝ :=
  1 / 2 * (S.m * (v.v₁ * v.v₁) + S.M * (v.v₂ * v.v₂) + S.m * (v.v₃ * v.v₃))

/-!

### C.2. The potential energy

-/

/-- The potential energy `½ k ((x₁ - x₂)² + (x₃ - x₂)²)` stored in the two bonds when the atoms
  are displaced by `q = (x₁, x₂, x₃)`. -/
noncomputable def potentialEnergy (q : ConfigurationSpace) : ℝ :=
  1 / 2 * S.k * ((q.x₁ - q.x₂) * (q.x₁ - q.x₂) + (q.x₃ - q.x₂) * (q.x₃ - q.x₂))

/-!

### C.3. The Lagrangian

-/

set_option linter.unusedVariables false in
/-- The Lagrangian of the molecule, the kinetic energy minus the potential energy, in the global
  coordinate: a function of time, of the coordinates `x` of a configuration and of the
  coordinates `v` of the velocities. -/
@[nolint unusedArguments]
noncomputable def lagrangian (t : Time) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  S.kineticEnergy (Velocity.ofVal v) - S.potentialEnergy (ConfigurationSpace.ofVal x)

/-!

## D. Momentum and force

### D.1. The momentum

-/

/-- The momenta `(m v₁, M v₂, m v₃)` of the atoms moving with velocities `v`. -/
noncomputable def momentum (v : Velocity) : Momentum :=
  ⟨S.m * v.v₁, S.M * v.v₂, S.m * v.v₃⟩

/-!

### D.2. The force

-/

/-- The forces the two bonds exert on the atoms in the configuration `q`, defined as minus the
  gradient of the potential energy in the global coordinate. -/
noncomputable def force (q : ConfigurationSpace) : Force :=
  Force.ofVal (- gradient (fun x => S.potentialEnergy (ConfigurationSpace.ofVal x)) q.val)

/-!

### D.3. The momentum as the gradient of the kinetic energy

-/

/-- The gradient of the kinetic energy, in the coordinates of the velocities, is the momentum. -/
lemma hasGradientAt_kineticEnergy (v : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun u => S.kineticEnergy (Velocity.ofVal u))
      (S.momentum (Velocity.ofVal v)).val v := by
  have hc (i : Fin 3) := hasGradientAt_coord i v
  have h : HasGradientAt (fun u => S.kineticEnergy (Velocity.ofVal u)) _ v :=
    (((((hc 0).mul (hc 0)).const_mul S.m).add (((hc 1).mul (hc 1)).const_mul S.M)).add
      (((hc 2).mul (hc 2)).const_mul S.m)).const_mul (1 / 2)
  convert h using 1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [momentum, Momentum.val, Velocity.ofVal] <;> ring

/-!

### D.4. The force from the gradient of the potential energy

-/

/-- The gradient of the potential energy, in the global coordinate, is
  `k (x₁ - x₂, 2 x₂ - x₁ - x₃, x₃ - x₂)`. -/
lemma hasGradientAt_potentialEnergy (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y => S.potentialEnergy (ConfigurationSpace.ofVal y))
      !₂[S.k * (x 0 - x 1), S.k * (2 * x 1 - x 0 - x 2), S.k * (x 2 - x 1)] x := by
  have hc (i : Fin 3) := hasGradientAt_coord i x
  have h : HasGradientAt (fun y => S.potentialEnergy (ConfigurationSpace.ofVal y)) _ x :=
    ((((hc 0).sub (hc 1)).mul ((hc 0).sub (hc 1))).add
      (((hc 2).sub (hc 1)).mul ((hc 2).sub (hc 1)))).const_mul (1 / 2 * S.k)
  convert h using 1
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp <;> ring

/-- The forces are `F₁ = -k (x₁ - x₂)`, `F₂ = -k (2 x₂ - x₁ - x₃)` and `F₃ = -k (x₃ - x₂)`. -/
lemma force_eq (q : ConfigurationSpace) :
    S.force q = ⟨-S.k * (q.x₁ - q.x₂), -S.k * (2 * q.x₂ - q.x₁ - q.x₃), -S.k * (q.x₃ - q.x₂)⟩ := by
  rw [force, (S.hasGradientAt_potentialEnergy q.val).gradient]
  ext <;> simp [Force.ofVal, ConfigurationSpace.val]

/-!

### D.5. The gradients of the Lagrangian

-/

/-- The gradient of the Lagrangian in the coordinates of the configuration is the force. -/
lemma gradient_lagrangian_position_eq (t : Time) (x v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y => S.lagrangian t y v) x = (S.force (ConfigurationSpace.ofVal x)).val := by
  have h : (fun y => S.lagrangian t y v) = fun y =>
      (-1) * S.potentialEnergy (ConfigurationSpace.ofVal y) +
        S.kineticEnergy (Velocity.ofVal v) := by
    funext y; simp [lagrangian]; ring
  rw [h, gradient_add_const, ((S.hasGradientAt_potentialEnergy x).const_mul (-1)).gradient,
    force_eq]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [Force.val, ConfigurationSpace.ofVal]

/-- The gradient of the Lagrangian in the coordinates of the velocities is the momentum. -/
lemma gradient_lagrangian_velocity_eq (t : Time) (x v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun w => S.lagrangian t x w) v = (S.momentum (Velocity.ofVal v)).val := by
  have h : (fun w => S.lagrangian t x w) = fun w =>
      S.kineticEnergy (Velocity.ofVal w) + -S.potentialEnergy (ConfigurationSpace.ofVal x) := by
    funext w; simp [lagrangian, sub_eq_add_neg]
  rw [h, gradient_add_const, (S.hasGradientAt_kineticEnergy v).gradient]

/-!

## E. The equations of motion

### E.1. The Euler-Lagrange equations

-/

/-- The equations of motion of the molecule along its axis: the Euler-Lagrange equations of its
  Lagrangian, for the coordinate curve of the trajectory. -/
def EquationOfMotion (γ : Trajectory) : Prop :=
  eulerLagrangeOp S.lagrangian (Trajectory.coord γ) = 0

/-!

### E.2. The Euler-Lagrange operator for a smooth trajectory

-/

open scoped ContDiff in
/-- For a smooth trajectory, the Euler-Lagrange operator is the force minus the rate of change of
  momentum, component by component `Fᵢ - mᵢ ẍᵢ`. -/
lemma eulerLagrangeOp_apply (γ : Trajectory) (hγ : ContDiff ℝ ∞ (Trajectory.coord γ))
    (t : Time) (i : Fin 3) :
    eulerLagrangeOp S.lagrangian (Trajectory.coord γ) t i =
      (S.force (γ t)).val i - S.mass i * Trajectory.acceleration γ t i := by
  have hv : Differentiable ℝ (∂ₜ (Trajectory.coord γ)) := deriv_differentiable_of_contDiff _ hγ
  have hp : Differentiable ℝ
      (fun t' => (S.momentum (Velocity.ofVal (∂ₜ (Trajectory.coord γ) t'))).val) := by
    apply differentiable_euclid
    intro j
    fin_cases j <;> simp [momentum, Momentum.val, Velocity.ofVal] <;> fun_prop
  rw [eulerLagrangeOp, PiLp.sub_apply, gradient_lagrangian_position_eq, Trajectory.coord_apply,
    ConfigurationSpace.ofVal_val]
  simp only [gradient_lagrangian_velocity_eq]
  rw [← deriv_euclid hp, Trajectory.acceleration, ← deriv_euclid hv]
  congr 1
  have h : (fun t' => (S.momentum (Velocity.ofVal (∂ₜ (Trajectory.coord γ) t'))).val i) =
      fun t' => ∂ₜ (Trajectory.coord γ) t' i * S.mass i := by
    funext t'
    fin_cases i <;> simp [momentum, Momentum.val, Velocity.ofVal, mass, mul_comm]
  rw [h, deriv_mul_const _ _ (by fun_prop), mul_comm]

/-!

### E.3. Newton's second law

-/

open scoped ContDiff in
/-- For a smooth trajectory, the equations of motion are Newton's second law `mᵢ ẍᵢ = Fᵢ` for
  each atom. -/
lemma equationOfMotion_iff_newtons_2nd_law (γ : Trajectory)
    (hγ : ContDiff ℝ ∞ (Trajectory.coord γ)) :
    S.EquationOfMotion γ ↔
      ∀ t i, S.mass i * Trajectory.acceleration γ t i = (S.force (γ t)).val i := by
  simp only [EquationOfMotion, funext_iff, Pi.zero_apply, PiLp.ext_iff, PiLp.zero_apply,
    S.eulerLagrangeOp_apply γ hγ, sub_eq_zero]
  exact forall₂_congr fun _ _ => eq_comm

end LinearTriatomic

end ClassicalMechanics
