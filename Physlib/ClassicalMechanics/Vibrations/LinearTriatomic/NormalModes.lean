/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.ClassicalMechanics.Vibrations.LinearTriatomic.Dynamics
/-!

# Normal modes of the linear triatomic molecule

## i. Overview

The equations of motion of the linear triatomic molecule along its axis are derived from its
Lagrangian in the `Dynamics` module; for a smooth trajectory they are Newton's second law
`mᵢ ẍᵢ = Fᵢ` for each atom.

A normal mode is a configuration `v`, the shape of the mode, at which the force is `-ω² mᵢ vᵢ`
on each atom; the trajectory `A cos (ω t + φ) v` then solves the equations of motion. There are
three longitudinal normal modes: a uniform translation with frequency zero, the symmetric stretch
`(1, 0, -1)` with `ω² = k / m`, in which the end atoms move in and out together about the fixed
centre, and the asymmetric stretch `(1, -2m / M, 1)` with `ω² = k (2m + M) / (m M)`, in which the
end atoms move one way and the centre the other.

## ii. Key results

- `LinearTriatomic.IsNormalMode` : a normal mode of a given angular frequency.
- `LinearTriatomic.equationOfMotion_normalModeTrajectory` : vibrating in a normal mode solves the
  equations of motion.
- `LinearTriatomic.isNormalMode_translationMode`, `LinearTriatomic.isNormalMode_symmetricStretch`,
  `LinearTriatomic.isNormalMode_asymmetricStretch` : the three longitudinal normal modes, with
  `ω² = 0`, `ω² = k / m` and `ω² = k (2m + M) / (m M)`.

## iii. Table of contents

- A. Normal modes
- B. The longitudinal normal modes

## iv. References

* Landau and Lifshitz, Mechanics, page 72, Section 24, Problem 1. [ref: landau_mechanics]
* Goldstein, Poole and Safko, Classical Mechanics, 3rd edition, Section 6.4 (Free Vibrations of a
  Linear Triatomic Molecule). [ref: goldstein_classicalmechanics]

-/

@[expose] public section

namespace ClassicalMechanics

namespace LinearTriatomic

open Time

variable (S : LinearTriatomic)

/-!

## A. Normal modes

-/

/-- The configuration `v` is a normal mode of angular frequency `ω` if the force on each atom in
  the configuration `v` is `-ω² mᵢ vᵢ`. -/
def IsNormalMode (v : ConfigurationSpace) (ω : ℝ) : Prop :=
  ∀ i, (S.force v).val i = -(ω ^ 2 * S.mass i) * v.val i

/-- The forces are linear in the displacements: scaling every displacement by `c` scales every
  force by `c`. -/
lemma force_ofVal_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (S.force (ConfigurationSpace.ofVal (c • u))).val i =
      c * (S.force (ConfigurationSpace.ofVal u)).val i := by
  fin_cases i <;> simp [force_eq, Force.val, ConfigurationSpace.ofVal] <;> ring

/-- The trajectory `t ↦ A cos (ω t + φ) v`, vibrating along `v` with angular frequency `ω`,
  amplitude `A` and phase `φ`. -/
noncomputable def normalModeTrajectory (v : ConfigurationSpace) (ω A φ : ℝ) :
    Trajectory :=
  fun t => ConfigurationSpace.ofVal ((A * Real.cos (ω * t.val + φ)) • v.val)

/-- At time `t` the atoms are displaced by `A cos (ω t + φ)` along `v`. -/
lemma coord_normalModeTrajectory (v : ConfigurationSpace) (ω A φ : ℝ) :
    Trajectory.coord (normalModeTrajectory v ω A φ) =
      fun t => (A * Real.cos (ω * t.val + φ)) • v.val := by
  funext t
  exact ConfigurationSpace.val_ofVal _

/-- The velocity of the trajectory `A cos (ω t + φ) v` is `-A ω sin (ω t + φ) v`. -/
lemma deriv_coord_normalModeTrajectory (v : ConfigurationSpace) (ω A φ : ℝ) (t : Time) :
    ∂ₜ (Trajectory.coord (normalModeTrajectory v ω A φ)) t =
      (-(A * ω) * Real.sin (ω * t.val + φ)) • v.val := by
  rw [coord_normalModeTrajectory]
  apply deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (A * Real.cos (ω * τ + φ)) • v.val)
  refine (((((hasDerivAt_id t.val).const_mul ω).add_const φ).cos.const_mul A).smul_const
    v.val).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  ring

/-- The acceleration of the trajectory `A cos (ω t + φ) v` is `-ω² A cos (ω t + φ) v`. -/
lemma acceleration_normalModeTrajectory (v : ConfigurationSpace) (ω A φ : ℝ)
    (t : Time) :
    Trajectory.acceleration (normalModeTrajectory v ω A φ) t =
      (-ω ^ 2) • Trajectory.coord (normalModeTrajectory v ω A φ) t := by
  rw [Trajectory.acceleration, funext (deriv_coord_normalModeTrajectory v ω A φ),
    coord_normalModeTrajectory, smul_smul]
  apply deriv_comp_toRealCLE_of_hasDerivAt
    (fun τ => (-(A * ω) * Real.sin (ω * τ + φ)) • v.val)
  refine (((((hasDerivAt_id t.val).const_mul ω).add_const φ).sin.const_mul
    (-(A * ω))).smul_const v.val).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  ring

/-- Vibrating in a normal mode of angular frequency `ω`, with any amplitude and phase, solves
  the equations of motion. -/
lemma equationOfMotion_normalModeTrajectory {v : ConfigurationSpace} {ω : ℝ}
    (h : S.IsNormalMode v ω) (A φ : ℝ) :
    S.EquationOfMotion (normalModeTrajectory v ω A φ) := by
  rw [equationOfMotion_iff_newtons_2nd_law _ _ (by
    rw [coord_normalModeTrajectory]; fun_prop)]
  intro t i
  rw [acceleration_normalModeTrajectory, coord_normalModeTrajectory, smul_smul,
    normalModeTrajectory, force_ofVal_smul, ConfigurationSpace.ofVal_val, PiLp.smul_apply,
    smul_eq_mul, h i]
  ring

/-!

## B. The longitudinal normal modes

-/

/-- The translation mode `(1, 1, 1)`: the molecule moves as a whole. -/
def translationMode : ConfigurationSpace := ⟨1, 1, 1⟩

/-- The symmetric stretch `(1, 0, -1)`: the end atoms move in and out together, mirror images of
  each other, while the centre atom stays fixed. -/
def symmetricStretch : ConfigurationSpace := ⟨1, 0, -1⟩

/-- The asymmetric stretch `(1, -2m / M, 1)`: the end atoms move one way and the centre atom the
  other, so that the centre of mass stays fixed. -/
noncomputable def asymmetricStretch : ConfigurationSpace := ⟨1, -2 * S.m / S.M, 1⟩

/-- The angular frequency `ω = √(k / m)` of the symmetric stretch. -/
noncomputable def symmetricStretchFrequency : ℝ := √(S.k / S.m)

/-- The angular frequency `ω = √(k (2m + M) / (m M))` of the asymmetric stretch. -/
noncomputable def asymmetricStretchFrequency : ℝ := √(S.k * (2 * S.m + S.M) / (S.m * S.M))

/-- The translation mode is a normal mode of frequency zero. -/
lemma isNormalMode_translationMode : S.IsNormalMode translationMode 0 := by
  intro i
  fin_cases i <;> norm_num [force_eq, Force.val, ConfigurationSpace.val, translationMode]

/-- The symmetric stretch is a normal mode with `ω² = k / m`. -/
lemma isNormalMode_symmetricStretch :
    S.IsNormalMode symmetricStretch S.symmetricStretchFrequency := by
  rw [IsNormalMode, symmetricStretchFrequency, Real.sq_sqrt (div_pos S.k_pos S.m_pos).le]
  have hm := S.m_pos.ne'
  intro i
  fin_cases i <;> simp [force_eq, Force.val, ConfigurationSpace.val, symmetricStretch, mass] <;>
    field_simp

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
  fin_cases i <;> simp [force_eq, Force.val, ConfigurationSpace.val, asymmetricStretch, mass] <;>
    field_simp <;> ring

end LinearTriatomic

TODO "Derive the frequency of the transverse (bending) vibration of a symmetric linear triatomic
  molecule, and show that the three longitudinal modes above are all the longitudinal modes."

end ClassicalMechanics
