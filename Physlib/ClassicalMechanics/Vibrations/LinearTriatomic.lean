/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan, Joseph Tooby-Smith
-/
module

public import Physlib.Meta.TODO.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!

# Vibrations of a symmetric linear triatomic molecule

## i. Overview

A symmetric linear triatomic molecule `A-B-A`, such as `CO₂`, has two end atoms of mass `m` and a
central atom of mass `M`, joined by two identical bonds of stiffness `k`. Along the axis of the
molecule the displacements `x₁, x₂, x₃` of the atoms from equilibrium obey
`m ẍ₁ = -k (x₁ - x₂)`, `M ẍ₂ = -k (2 x₂ - x₁ - x₃)` and `m ẍ₃ = -k (x₃ - x₂)`.

The longitudinal normal modes are the eigenvectors of the map sending the displacements to the
accelerations. There are three: a uniform translation with frequency zero, the symmetric stretch
`(1, 0, -1)` with `ω² = k / m`, in which the end atoms move in and out together about the fixed
centre, and the asymmetric stretch `(1, -2m / M, 1)` with `ω² = k (2m + M) / (m M)`, in which the
end atoms move one way and the centre the other.

## ii. Key results

- `LinearTriatomic.acceleration`: the accelerations of the atoms for given displacements.
- `LinearTriatomic.symmetricStretchFrequency`, `LinearTriatomic.asymmetricStretchFrequency`: the
  angular frequencies of the two stretching modes.
- `LinearTriatomic.acceleration_translationMode`: the translation mode has frequency zero.
- `LinearTriatomic.acceleration_symmetricStretch`: the symmetric stretch has `ω² = k / m`.
- `LinearTriatomic.acceleration_asymmetricStretch`: the asymmetric stretch has
  `ω² = k (2m + M) / (m M)`.

## iii. Table of contents

- A. The molecule and its equations of motion
- B. The longitudinal normal modes

## iv. References

* Landau and Lifshitz, Mechanics, page 72, Section 24, Problem 1. [ref: landau_mechanics]
* Goldstein, Poole and Safko, Classical Mechanics, 3rd edition, Section 6.4 (Free Vibrations of a
  Linear Triatomic Molecule). [ref: goldstein_classicalmechanics]

-/

@[expose] public section

namespace ClassicalMechanics

/-!

## A. The molecule and its equations of motion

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

variable (S : LinearTriatomic)

/-- The accelerations `(ẍ₁, ẍ₂, ẍ₃)` of the atoms when their displacements along the axis from
  equilibrium are `x = (x₁, x₂, x₃)`. -/
noncomputable def acceleration (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(S.k / S.m) * (x 0 - x 1), -(S.k / S.M) * (2 * x 1 - x 0 - x 2),
    -(S.k / S.m) * (x 2 - x 1)]

/-!

## B. The longitudinal normal modes

-/

/-- The translation mode `(1, 1, 1)`: the molecule moves as a whole. -/
def translationMode : Fin 3 → ℝ := ![1, 1, 1]

/-- The symmetric stretch `(1, 0, -1)`: the end atoms move in and out together, mirror images of
  each other, while the centre atom stays fixed. -/
def symmetricStretch : Fin 3 → ℝ := ![1, 0, -1]

/-- The asymmetric stretch `(1, -2m / M, 1)`: the end atoms move one way and the centre atom the
  other, so that the centre of mass stays fixed. -/
noncomputable def asymmetricStretch : Fin 3 → ℝ := ![1, -2 * S.m / S.M, 1]

/-- The angular frequency `ω = √(k / m)` of the symmetric stretch. -/
noncomputable def symmetricStretchFrequency : ℝ := √(S.k / S.m)

/-- The angular frequency `ω = √(k (2m + M) / (m M))` of the asymmetric stretch. -/
noncomputable def asymmetricStretchFrequency : ℝ := √(S.k * (2 * S.m + S.M) / (S.m * S.M))

/-- The translation mode is a normal mode of frequency zero. -/
lemma acceleration_translationMode : S.acceleration translationMode = 0 := by
  funext i
  fin_cases i <;> norm_num [acceleration, translationMode]

/-- The symmetric stretch is a normal mode with `ω² = k / m`. -/
lemma acceleration_symmetricStretch :
    S.acceleration symmetricStretch = -S.symmetricStretchFrequency ^ 2 • symmetricStretch := by
  rw [symmetricStretchFrequency, Real.sq_sqrt (div_pos S.k_pos S.m_pos).le]
  funext i
  fin_cases i <;> simp [acceleration, symmetricStretch]

/-- The asymmetric stretch is a normal mode with `ω² = k (2m + M) / (m M)`. -/
lemma acceleration_asymmetricStretch :
    S.acceleration S.asymmetricStretch =
      -S.asymmetricStretchFrequency ^ 2 • S.asymmetricStretch := by
  have := S.m_pos
  have := S.M_pos
  have := S.k_pos
  rw [asymmetricStretchFrequency, Real.sq_sqrt (by positivity)]
  have hm := S.m_pos.ne'
  have hM := S.M_pos.ne'
  funext i
  fin_cases i <;> simp [acceleration, asymmetricStretch] <;> field_simp <;> ring

end LinearTriatomic

TODO "Derive the frequency of the transverse (bending) vibration of a symmetric linear triatomic
  molecule, and show that the three longitudinal modes above are all the longitudinal modes."

end ClassicalMechanics
