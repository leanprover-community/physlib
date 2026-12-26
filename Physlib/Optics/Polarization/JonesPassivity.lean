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

A quadratic form characterizes Jones passivity in terms of input and output intensities.

## i. Overview

A Jones matrix acts on the two transverse components of a light field. If input and output
use the same intensity normalization, passivity means that no input polarization is amplified.
The difference between the incident and outgoing intensities is the quadratic form of
`1 - Jᴴ J`. This gives a matrix test for passivity and a rule for cascading passive elements.

The normalization matters at a dielectric interface, where the transmitted power can carry
an additional factor depending on the refractive indices and the propagation angles.

## ii. Key results

- `Optics.JonesMatrix.passivityDefect_apply` expresses the intensity difference.
- `Optics.JonesMatrix.isPassive_iff` characterizes passivity on all Jones inputs.
- `Optics.JonesMatrix.IsPassive.mul` proves closure under composition.

## iii. Table of contents

- A. Jones intensity and the quadratic form
- B. Passivity and composition

## iv. References

The argument uses the intensity convention of `Physlib.Optics.Polarization.Jones` and
the quadratic form criterion `Matrix.posSemidef_iff_dotProduct_mulVec` in Mathlib.

-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Optics

/-!

## A. Jones intensity and the quadratic form

-/

/-- The Hermitian self-product of a Jones vector is its total intensity. -/
lemma JonesVector.intensity_eq_dotProduct (v : JonesVector) :
    (v.intensity : ℂ) = star v.val.ofLp ⬝ᵥ v.val.ofLp := by
  rw [JonesVector.intensity, JonesVector.norm_eq_val, Complex.ofReal_pow, dotProduct_comm]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v.val).symm

namespace JonesMatrix

/-- The quadratic form of the passivity defect gives the intensity lost by the input. -/
lemma passivityDefect_apply (J : JonesMatrix) (v : JonesVector) :
    star v.val.ofLp ⬝ᵥ ((1 - J.matᴴ * J.mat) *ᵥ v.val.ofLp) =
      ((v.intensity - (J • v).intensity : ℝ) : ℂ) := by
  have h : (J • v).val.ofLp = J.mat *ᵥ v.val.ofLp := by
    rw [val_smul, WithLp.ofLp_smul, Matrix.smul_eq_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, Complex.ofReal_sub,
    v.intensity_eq_dotProduct, (J • v).intensity_eq_dotProduct, h]

/-!

## B. Passivity and composition

-/

/-- A Jones matrix is passive when the difference between the identity and its Gram
matrix is positive semidefinite. -/
def IsPassive (J : JonesMatrix) : Prop :=
  (1 - J.matᴴ * J.mat).PosSemidef

/-- A passive element cannot increase the intensity of any incident Jones vector. -/
lemma IsPassive.intensity_le {J : JonesMatrix} (hJ : J.IsPassive) (v : JonesVector) :
    (J • v).intensity ≤ v.intensity := by
  have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hJ v.val.ofLp
  rw [passivityDefect_apply] at h
  exact sub_nonneg.mp (Complex.zero_le_real.mp h)

/-- The matrix test is equivalent to non-amplification for every incident polarization. -/
lemma isPassive_iff (J : JonesMatrix) :
    J.IsPassive ↔ ∀ v : JonesVector, (J • v).intensity ≤ v.intensity := by
  refine ⟨fun h => h.intensity_le, fun h => ?_⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self J.mat))
  intro x
  let v : JonesVector := ⟨WithLp.toLp 2 x⟩
  change 0 ≤ star v.val.ofLp ⬝ᵥ ((1 - J.matᴴ * J.mat) *ᵥ v.val.ofLp)
  rw [passivityDefect_apply]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h v))

/-- Passing first through `B` and then through `A` preserves passivity. -/
lemma IsPassive.mul {A B : JonesMatrix} (hA : A.IsPassive) (hB : B.IsPassive) :
    (A * B).IsPassive := by
  rw [isPassive_iff]
  intro v
  rw [mul_smul]
  exact (hA.intensity_le (B • v)).trans (hB.intensity_le v)

end JonesMatrix

end Optics
