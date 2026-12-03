/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalMechanics.ConfigurationSpace.Basic
public import Physlib.Meta.TODO.Basic
public import Physlib.SpaceAndTime.Time.Derivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# Vibrations of a symmetric linear triatomic molecule

## i. Overview

A symmetric linear triatomic molecule `A-B-A`, such as `CO₂`, has two end atoms of mass `m` and a
central atom of mass `M`, joined by two identical bonds of stiffness `k`. For motion along the
axis of the molecule a configuration is the triple `(x₁, x₂, x₃)` of displacements of the atoms
from equilibrium, so the configuration space is `ℝ³`. A trajectory is a curve in this space, and
its velocity and acceleration are its first and second time derivatives.

The bonds exert the forces `F₁ = -k (x₁ - x₂)`, `F₂ = -k (2 x₂ - x₁ - x₃)` and
`F₃ = -k (x₃ - x₂)`, and the equations of motion are Newton's second law `mᵢ ẍᵢ = Fᵢ` for each
atom.

A normal mode is a direction `v` in configuration space along which the force is `-ω² mᵢ vᵢ` on
each atom; the trajectory `A cos (ω t + φ) v` then solves the equations of motion. There are three
longitudinal normal modes: a uniform translation with frequency zero, the symmetric stretch
`(1, 0, -1)` with `ω² = k / m`, in which the end atoms move in and out together about the fixed
centre, and the asymmetric stretch `(1, -2m / M, 1)` with `ω² = k (2m + M) / (m M)`, in which the
end atoms move one way and the centre the other.

## ii. Key results

- `LinearTriatomic.configurationSpace`: the configuration space `ℝ³` of axial displacements.
- `LinearTriatomic.Trajectory.velocity`, `LinearTriatomic.Trajectory.acceleration`: the velocity
  and acceleration of a trajectory.
- `LinearTriatomic.EquationOfMotion`: Newton's second law for each atom.
- `LinearTriatomic.IsNormalMode`: a normal mode of a given angular frequency.
- `LinearTriatomic.equationOfMotion_normalModeTrajectory`: vibrating in a normal mode solves the
  equations of motion.
- `LinearTriatomic.isNormalMode_translationMode`, `LinearTriatomic.isNormalMode_symmetricStretch`,
  `LinearTriatomic.isNormalMode_asymmetricStretch`: the three longitudinal normal modes, with
  `ω² = 0`, `ω² = k / m` and `ω² = k (2m + M) / (m M)`.

## iii. Table of contents

- A. The molecule
- B. The configuration space and trajectories
- C. The equations of motion
- D. Normal modes
- E. The longitudinal normal modes

## iv. References

* Landau and Lifshitz, Mechanics, page 72, Section 24, Problem 1. [ref: landau_mechanics]
* Goldstein, Poole and Safko, Classical Mechanics, 3rd edition, Section 6.4 (Free Vibrations of a
  Linear Triatomic Molecule). [ref: goldstein_classicalmechanics]

-/

@[expose] public section

namespace ClassicalMechanics

open scoped Manifold
open Time

/-!

## A. The molecule

-/

/-- A symmetric linear triatomic molecule: end atoms of mass `m`, a central atom of mass `M` and
  two identical bonds of stiffness `k`. -/
structure LinearTriatomic where
  /-- The mass `m` of each end atom. -/
  m : ℝ
  /-- The mass `M` of the central atom. -/
  M : ℝ
  /-- The stiffness `k` of each bond. -/
  k : ℝ
  /-- The end atoms have positive mass. -/
  m_pos : 0 < m
  /-- The central atom has positive mass. -/
  M_pos : 0 < M
  /-- The bonds have positive stiffness. -/
  k_pos : 0 < k

namespace LinearTriatomic

/-!

## B. The configuration space and trajectories

-/

/-- The configuration space of the molecule for motion along its axis: the displacements
  `(x₁, x₂, x₃)` of the three atoms from equilibrium. -/
noncomputable abbrev configurationSpace : ConfigurationSpace (𝓡 3) where
  carrier := EuclideanSpace ℝ (Fin 3)

/-- A trajectory of the molecule: a curve in its configuration space. -/
abbrev Trajectory := Time → configurationSpace

namespace Trajectory

/-- The velocities `(ẋ₁, ẋ₂, ẋ₃)` of the atoms along a trajectory. -/
noncomputable def velocity (γ : Trajectory) : Time → EuclideanSpace ℝ (Fin 3) := ∂ₜ γ

/-- The accelerations `(ẍ₁, ẍ₂, ẍ₃)` of the atoms along a trajectory. -/
noncomputable def acceleration (γ : Trajectory) : Time → EuclideanSpace ℝ (Fin 3) :=
  ∂ₜ (velocity γ)

end Trajectory

/-!

## C. The equations of motion

-/

variable (S : LinearTriatomic)

/-- The masses `(m, M, m)` of the three atoms. -/
def mass : Fin 3 → ℝ := ![S.m, S.M, S.m]

/-- The forces `(F₁, F₂, F₃)` the two bonds exert on the atoms when their displacements are
  `x = (x₁, x₂, x₃)`. -/
noncomputable def force (x : configurationSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-S.k * (x 0 - x 1), -S.k * (2 * x 1 - x 0 - x 2), -S.k * (x 2 - x 1)]

/-- The forces are linear in the displacements: scaling every displacement by `c` scales every
  force by `c`. -/
lemma force_smul (c : ℝ) (x : configurationSpace) : S.force (c • x) = c • S.force x := by
  ext i
  fin_cases i <;> simp [force] <;> ring

/-- The equations of motion of the molecule along its axis: Newton's second law `mᵢ ẍᵢ = Fᵢ`
  for each atom. -/
def EquationOfMotion (γ : Trajectory) : Prop :=
  ∀ t i, S.mass i * Trajectory.acceleration γ t i = S.force (γ t) i

/-!

## D. Normal modes

-/

/-- The direction `v` in configuration space is a normal mode of angular frequency `ω` if the
  force on each atom at the displacement `v` is `-ω² mᵢ vᵢ`. -/
def IsNormalMode (v : configurationSpace) (ω : ℝ) : Prop :=
  ∀ i, S.force v i = -(ω ^ 2 * S.mass i) * v i

/-- The trajectory `t ↦ A cos (ω t + φ) v`, vibrating along `v` with angular frequency `ω`,
  amplitude `A` and phase `φ`. -/
noncomputable def normalModeTrajectory (v : configurationSpace) (ω A φ : ℝ) : Trajectory :=
  fun t => (A * Real.cos (ω * t.val + φ)) • v

/-- At time `t` the molecule is displaced by `A cos (ω t + φ)` along `v`. -/
lemma normalModeTrajectory_apply (v : configurationSpace) (ω A φ : ℝ) (t : Time) :
    normalModeTrajectory v ω A φ t = (A * Real.cos (ω * t.val + φ)) • v := rfl

/-- The velocity of the trajectory `A cos (ω t + φ) v` is `-A ω sin (ω t + φ) v`. -/
lemma velocity_normalModeTrajectory (v : configurationSpace) (ω A φ : ℝ) (t : Time) :
    Trajectory.velocity (normalModeTrajectory v ω A φ) t =
      (-(A * ω) * Real.sin (ω * t.val + φ)) • v := by
  apply deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (A * Real.cos (ω * τ + φ)) • v)
  refine (((((hasDerivAt_id t.val).const_mul ω).add_const φ).cos.const_mul A).smul_const
    v).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  ring

/-- The acceleration of the trajectory `A cos (ω t + φ) v` is `-ω² A cos (ω t + φ) v`. -/
lemma acceleration_normalModeTrajectory (v : configurationSpace) (ω A φ : ℝ) (t : Time) :
    Trajectory.acceleration (normalModeTrajectory v ω A φ) t =
      (-ω ^ 2) • normalModeTrajectory v ω A φ t := by
  rw [Trajectory.acceleration, funext (velocity_normalModeTrajectory v ω A φ),
    normalModeTrajectory_apply, smul_smul]
  apply deriv_comp_toRealCLE_of_hasDerivAt
    (fun τ => (-(A * ω) * Real.sin (ω * τ + φ)) • v)
  refine (((((hasDerivAt_id t.val).const_mul ω).add_const φ).sin.const_mul
    (-(A * ω))).smul_const v).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  ring

/-- Vibrating in a normal mode of angular frequency `ω`, with any amplitude and phase, solves
  the equations of motion. -/
lemma equationOfMotion_normalModeTrajectory {v : configurationSpace} {ω : ℝ}
    (h : S.IsNormalMode v ω) (A φ : ℝ) :
    S.EquationOfMotion (normalModeTrajectory v ω A φ) := by
  intro t i
  rw [acceleration_normalModeTrajectory, normalModeTrajectory_apply, smul_smul, force_smul,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h i]
  ring

/-!

## E. The longitudinal normal modes

-/

/-- The translation mode `(1, 1, 1)`: the molecule moves as a whole. -/
noncomputable def translationMode : configurationSpace := !₂[1, 1, 1]

/-- The symmetric stretch `(1, 0, -1)`: the end atoms move in and out together, mirror images of
  each other, while the centre atom stays fixed. -/
noncomputable def symmetricStretch : configurationSpace := !₂[1, 0, -1]

/-- The asymmetric stretch `(1, -2m / M, 1)`: the end atoms move one way and the centre atom the
  other, so that the centre of mass stays fixed. -/
noncomputable def asymmetricStretch : configurationSpace := !₂[1, -2 * S.m / S.M, 1]

/-- The angular frequency `ω = √(k / m)` of the symmetric stretch. -/
noncomputable def symmetricStretchFrequency : ℝ := √(S.k / S.m)

/-- The angular frequency `ω = √(k (2m + M) / (m M))` of the asymmetric stretch. -/
noncomputable def asymmetricStretchFrequency : ℝ := √(S.k * (2 * S.m + S.M) / (S.m * S.M))

/-- The translation mode is a normal mode of frequency zero. -/
lemma isNormalMode_translationMode : S.IsNormalMode translationMode 0 := by
  intro i
  fin_cases i <;> norm_num [force, translationMode]

/-- The symmetric stretch is a normal mode with `ω² = k / m`. -/
lemma isNormalMode_symmetricStretch :
    S.IsNormalMode symmetricStretch S.symmetricStretchFrequency := by
  rw [IsNormalMode, symmetricStretchFrequency, Real.sq_sqrt (div_pos S.k_pos S.m_pos).le]
  have hm := S.m_pos.ne'
  intro i
  fin_cases i <;> simp [force, symmetricStretch, mass] <;> field_simp

/-- The asymmetric stretch is a normal mode with `ω² = k (2m + M) / (m M)`. -/
lemma isNormalMode_asymmetricStretch :
    S.IsNormalMode S.asymmetricStretch S.asymmetricStretchFrequency := by
  have := S.m_pos
  have := S.M_pos
  have := S.k_pos
  rw [IsNormalMode, asymmetricStretchFrequency, Real.sq_sqrt (by positivity)]
  have hm := S.m_pos.ne'
  have hM := S.M_pos.ne'
  intro i
  fin_cases i <;> simp [force, asymmetricStretch, mass] <;> field_simp <;> ring

end LinearTriatomic

TODO "Derive the frequency of the transverse (bending) vibration of a symmetric linear triatomic
  molecule, and show that the three longitudinal modes above are all the longitudinal modes."

end ClassicalMechanics
