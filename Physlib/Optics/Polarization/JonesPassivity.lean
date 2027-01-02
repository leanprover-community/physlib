/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Jones
public import Mathlib.Analysis.Matrix.PosDef

/-!

# Passivity of Jones matrices

Intensity non-amplification characterizes Jones passivity via the loss matrix `1 - J† * J`.

## i. Overview

A Jones matrix acts on the two transverse components of a light field. If input and output
use the same intensity normalization, a passive element never amplifies any input polarization.
The difference between incident and outgoing intensities is the quadratic form of the loss
matrix `1 - J† * J`, so passivity is equivalent to positive semidefiniteness of `lossMatrix`.

The normalization matters at a dielectric interface, where the transmitted power can carry
an additional factor depending on the refractive indices and the propagation angles.
The argument uses the intensity convention of `Physlib.Optics.Polarization.Jones` and
the quadratic form criterion `Matrix.posSemidef_iff_dotProduct_mulVec` in Mathlib.

## ii. Key results

- `Optics.JonesMatrix.lossMatrix` : The loss matrix `1 - J† * J`.
- `Optics.JonesMatrix.lossMatrix_isHermitian` : Hermiticity of the loss matrix.
- `Optics.JonesMatrix.lossMatrix_inner` : Intensity drop as a Hermitian quadratic form.
- `Optics.JonesMatrix.IsPassive` : Physical intensity non-amplification predicate.
- `Optics.JonesMatrix.isPassive_iff_posSemidef` : Equivalence with `lossMatrix` positivity.
- `Optics.JonesMatrix.IsPassive.posSemidef` : Dot-notation corollary for passive matrices.
- `Optics.JonesMatrix.isPassive_one` : The identity element is passive.
- `Optics.JonesMatrix.isPassive_zero` : The zero element is passive.
- `Optics.JonesMatrix.IsPassive.mul` : Closure of passive elements under composition.

## iii. Table of contents

- A. Loss matrix
- B. Passivity and composition

## iv. References

There are currently no external references for this file.

-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Optics.JonesMatrix

namespace Optics

namespace JonesMatrix

/-!

## A. Loss matrix

-/

/-- The loss matrix `1 - J† * J` measuring intensity attenuation of a Jones matrix. -/
def lossMatrix (J : JonesMatrix) : JonesMatrix :=
  1 - J† * J

@[simp]
lemma mat_lossMatrix (J : JonesMatrix) : J.lossMatrix.mat = 1 - J.matᴴ * J.mat := rfl

/-- The loss matrix of any Jones matrix is Hermitian. -/
lemma lossMatrix_isHermitian (J : JonesMatrix) : J.lossMatrix.mat.IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self J.mat)

/-- The Hermitian quadratic form of the loss matrix equals the intensity lost by the input. -/
lemma lossMatrix_inner (J : JonesMatrix) (v : JonesVector) :
    ⟪v, J.lossMatrix • v⟫_ℂ = ((v.intensity - (J • v).intensity : ℝ) : ℂ) := by
  rw [lossMatrix, sub_smul, one_smul, inner_sub_right, mul_smul, inner_smul_right]
  simp [JonesVector.intensity_eq_inner]

/-!

## B. Passivity and composition

-/

/-- A Jones matrix is passive when it does not amplify the intensity of any
incident Jones vector. -/
def IsPassive (J : JonesMatrix) : Prop :=
  ∀ v : JonesVector, (J • v).intensity ≤ v.intensity

/-- A Jones matrix is passive if and only if its loss matrix is positive semidefinite. -/
lemma isPassive_iff_posSemidef (J : JonesMatrix) :
    J.IsPassive ↔ J.lossMatrix.mat.PosSemidef := by
  rw [IsPassive, Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right J.lossMatrix_isHermitian]
  refine (JonesVector.equivEuclidean.trans (WithLp.equiv 2 _)).forall_congr fun v => ?_
  rw [← sub_nonneg, ← Complex.zero_le_real, ← lossMatrix_inner]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, JonesVector.equivEuclidean]

/-- A passive Jones matrix has a positive semidefinite loss matrix. -/
lemma IsPassive.posSemidef {J : JonesMatrix} (hJ : J.IsPassive) :
    J.lossMatrix.mat.PosSemidef :=
  (isPassive_iff_posSemidef J).mp hJ

/-- The identity Jones matrix is passive. -/
lemma isPassive_one : (1 : JonesMatrix).IsPassive := by
  intro v
  rw [one_smul]

/-- The zero Jones matrix is passive. -/
lemma isPassive_zero : (0 : JonesMatrix).IsPassive := by
  intro v
  rw [zero_smul]
  simp [JonesVector.intensity]

/-- Passing first through `B` and then through `A` preserves passivity. -/
lemma IsPassive.mul {A B : JonesMatrix} (hA : A.IsPassive) (hB : B.IsPassive) :
    (A * B).IsPassive := by
  intro v
  rw [mul_smul]
  exact (hA (B • v)).trans (hB v)

end JonesMatrix

end Optics
