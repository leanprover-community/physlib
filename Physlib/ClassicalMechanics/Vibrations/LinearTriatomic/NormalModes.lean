/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalMechanics.Vibrations.LinearTriatomic.Trajectory
public import Physlib.Meta.TODO.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# Normal modes of the linear triatomic molecule

## i. Overview

When the atoms of the linear triatomic molecule are displaced along its axis by
`(x₁, x₂, x₃)`, the bonds exert the forces `F₁ = -k (x₁ - x₂)`, `F₂ = -k (2 x₂ - x₁ - x₃)` and
`F₃ = -k (x₃ - x₂)`. The equations of motion are Newton's second law `mᵢ ẍᵢ = Fᵢ` for each
atom, with the accelerations taken from the trajectory.

A normal mode is a direction `v` of displacement along which the force is `-ω² mᵢ vᵢ` on each
atom; the trajectory `A cos (ω t + φ) v` then solves the equations of motion. There are three
longitudinal normal modes: a uniform translation with frequency zero, the symmetric stretch
`(1, 0, -1)` with `ω² = k / m`, in which the end atoms move in and out together about the fixed
centre, and the asymmetric stretch `(1, -2m / M, 1)` with `ω² = k (2m + M) / (m M)`, in which the
end atoms move one way and the centre the other.

## ii. Key results

- `LinearTriatomic.force` : the forces the bonds exert on the atoms.
- `LinearTriatomic.EquationOfMotion` : Newton's second law for each atom.
- `LinearTriatomic.IsNormalMode` : a normal mode of a given angular frequency.
- `LinearTriatomic.equationOfMotion_normalModeTrajectory` : vibrating in a normal mode solves the
  equations of motion.
- `LinearTriatomic.isNormalMode_translationMode`, `LinearTriatomic.isNormalMode_symmetricStretch`,
  `LinearTriatomic.isNormalMode_asymmetricStretch` : the three longitudinal normal modes, with
  `ω² = 0`, `ω² = k / m` and `ω² = k (2m + M) / (m M)`.

## iii. Table of contents

- A. The equations of motion
- B. Normal modes
- C. The longitudinal normal modes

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

## A. The equations of motion

-/

variable (S : LinearTriatomic)

/-- The masses `(m, M, m)` of the three atoms. -/
def mass : Fin 3 → ℝ := ![S.m, S.M, S.m]

/-- The forces `(F₁, F₂, F₃)` the two bonds exert on the atoms when their displacements from
  equilibrium are `x = (x₁, x₂, x₃)`. -/
noncomputable def force (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-S.k * (x 0 - x 1), -S.k * (2 * x 1 - x 0 - x 2), -S.k * (x 2 - x 1)]

/-- The forces are linear in the displacements: scaling every displacement by `c` scales every
  force by `c`. -/
lemma force_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : S.force (c • x) = c • S.force x := by
  ext i
  fin_cases i <;> simp [force] <;> ring

/-- The equations of motion of the molecule along its axis: Newton's second law `mᵢ ẍᵢ = Fᵢ`
  for each atom. -/
def EquationOfMotion (γ : Trajectory) : Prop :=
  ∀ t i, S.mass i * Trajectory.acceleration γ t i = S.force (Trajectory.coord γ t) i

/-!

## B. Normal modes

-/

/-- The displacement direction `v` is a normal mode of angular frequency `ω` if the force on each
  atom at the displacement `v` is `-ω² mᵢ vᵢ`. -/
def IsNormalMode (v : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) : Prop :=
  ∀ i, S.force v i = -(ω ^ 2 * S.mass i) * v i

/-- The trajectory `t ↦ A cos (ω t + φ) v`, vibrating along `v` with angular frequency `ω`,
  amplitude `A` and phase `φ`. -/
noncomputable def normalModeTrajectory (v : EuclideanSpace ℝ (Fin 3)) (ω A φ : ℝ) :
    Trajectory :=
  fun t => ⟨(A * Real.cos (ω * t.val + φ)) • v⟩

/-- At time `t` the atoms are displaced by `A cos (ω t + φ)` along `v`. -/
lemma coord_normalModeTrajectory (v : EuclideanSpace ℝ (Fin 3)) (ω A φ : ℝ) :
    Trajectory.coord (normalModeTrajectory v ω A φ) =
      fun t => (A * Real.cos (ω * t.val + φ)) • v := rfl

/-- The velocity of the trajectory `A cos (ω t + φ) v` is `-A ω sin (ω t + φ) v`. -/
lemma deriv_coord_normalModeTrajectory (v : EuclideanSpace ℝ (Fin 3)) (ω A φ : ℝ) (t : Time) :
    ∂ₜ (Trajectory.coord (normalModeTrajectory v ω A φ)) t =
      (-(A * ω) * Real.sin (ω * t.val + φ)) • v := by
  rw [coord_normalModeTrajectory]
  apply deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (A * Real.cos (ω * τ + φ)) • v)
  refine (((((hasDerivAt_id t.val).const_mul ω).add_const φ).cos.const_mul A).smul_const
    v).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  ring

/-- The acceleration of the trajectory `A cos (ω t + φ) v` is `-ω² A cos (ω t + φ) v`. -/
lemma acceleration_normalModeTrajectory (v : EuclideanSpace ℝ (Fin 3)) (ω A φ : ℝ)
    (t : Time) :
    Trajectory.acceleration (normalModeTrajectory v ω A φ) t =
      (-ω ^ 2) • Trajectory.coord (normalModeTrajectory v ω A φ) t := by
  rw [Trajectory.acceleration, funext (deriv_coord_normalModeTrajectory v ω A φ),
    coord_normalModeTrajectory, smul_smul]
  apply deriv_comp_toRealCLE_of_hasDerivAt
    (fun τ => (-(A * ω) * Real.sin (ω * τ + φ)) • v)
  refine (((((hasDerivAt_id t.val).const_mul ω).add_const φ).sin.const_mul
    (-(A * ω))).smul_const v).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  ring

/-- Vibrating in a normal mode of angular frequency `ω`, with any amplitude and phase, solves
  the equations of motion. -/
lemma equationOfMotion_normalModeTrajectory {v : EuclideanSpace ℝ (Fin 3)} {ω : ℝ}
    (h : S.IsNormalMode v ω) (A φ : ℝ) :
    S.EquationOfMotion (normalModeTrajectory v ω A φ) := by
  intro t i
  rw [acceleration_normalModeTrajectory, coord_normalModeTrajectory, smul_smul, force_smul,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h i]
  ring

/-!

## C. The longitudinal normal modes

-/

/-- The translation mode `(1, 1, 1)`: the molecule moves as a whole. -/
noncomputable def translationMode : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]

/-- The symmetric stretch `(1, 0, -1)`: the end atoms move in and out together, mirror images of
  each other, while the centre atom stays fixed. -/
noncomputable def symmetricStretch : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, -1]

/-- The asymmetric stretch `(1, -2m / M, 1)`: the end atoms move one way and the centre atom the
  other, so that the centre of mass stays fixed. -/
noncomputable def asymmetricStretch : EuclideanSpace ℝ (Fin 3) := !₂[1, -2 * S.m / S.M, 1]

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
