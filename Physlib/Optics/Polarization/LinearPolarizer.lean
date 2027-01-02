/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.JonesPassivity

/-!

# Ideal linear polarizers and Malus' law

Projecting a linearly polarized Jones field onto the transmission axis gives Malus' law.

## i. Overview

In a fixed transverse frame the unit field at angle `θ` has components `cos θ` and `sin θ`.
An ideal linear polarizer transmits the orthogonal projection onto this axis. For a
linearly polarized input the amplitude acquires a cosine factor, so the transmitted
intensity is the incident intensity times the squared cosine of the relative angle.
Angles are in radians and the input amplitude may be any complex number.

## ii. Key results

- `Optics.JonesMatrix.linearPolarizer_smul` gives the projection of an arbitrary field.
- `Optics.JonesMatrix.linearPolarizer_isPassive` proves that the device is passive.
- `Optics.JonesMatrix.malus_law` gives the transmitted intensity.

## iii. Table of contents

- A. Linear polarization axes
- B. Ideal linear polarizers
- C. Malus' law

## iv. References

The calculation uses the field and intensity conventions in
`Physlib.Optics.Polarization.Jones` and the passivity test in
`Physlib.Optics.Polarization.JonesPassivity`.

-/

@[expose] public section

open scoped Matrix

namespace Optics

/-!

## A. Linear polarization axes

-/

namespace JonesVector

/-- Unit linearly polarized field at angle `θ` from the first transverse axis. -/
noncomputable def linearAxis (θ : ℝ) : JonesVector :=
  ⟨WithLp.toLp 2 ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)]⟩

/-- The overlap of two linear polarization axes depends only on their relative angle. -/
lemma linearAxis_overlap (θ φ : ℝ) :
    star (linearAxis θ).val.ofLp ⬝ᵥ (linearAxis φ).val.ofLp = (Real.cos (φ - θ) : ℂ) := by
  simp [linearAxis, dotProduct, Fin.sum_univ_two, Real.cos_sub, mul_comm,
    -Complex.ofReal_cos, -Complex.ofReal_sin]

@[simp]
lemma linearAxis_intensity (θ : ℝ) : (linearAxis θ).intensity = 1 := by
  apply Complex.ofReal_injective
  rw [intensity_eq_inner, inner_eq_val, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, linearAxis_overlap]
  simp

/-- Multiplying a field by a complex amplitude scales its intensity by the squared modulus. -/
lemma intensity_smul (a : ℂ) (v : JonesVector) :
    (a • v).intensity = ‖a‖ ^ 2 * v.intensity := by
  rw [intensity, intensity, norm_smul, mul_pow]

end JonesVector

/-!

## B. Ideal linear polarizers

-/

namespace JonesMatrix

open JonesVector

/-- The outer product of the transmission axis with its adjoint. -/
noncomputable def linearPolarizer (θ : ℝ) : JonesMatrix :=
  ⟨Matrix.vecMulVec (linearAxis θ).val.ofLp (star (linearAxis θ).val.ofLp)⟩

/-- Only the component of the input field along the transmission axis survives. -/
lemma linearPolarizer_smul (θ : ℝ) (v : JonesVector) :
    linearPolarizer θ • v = inner ℂ (linearAxis θ) v • linearAxis θ := by
  apply JonesVector.ext
  rw [JonesMatrix.val_smul, JonesVector.val_smul, JonesVector.inner_eq_val,
    EuclideanSpace.inner_eq_star_dotProduct]
  ext i
  change (Matrix.vecMulVec _ _ *ᵥ v.val.ofLp) i = _ * _
  rw [Matrix.vecMulVec_mulVec, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_comm, dotProduct_comm]
  rfl

/-- Repeating the same ideal polarizer leaves the transmitted field unchanged. -/
lemma linearPolarizer_idempotent (θ : ℝ) :
    linearPolarizer θ * linearPolarizer θ = linearPolarizer θ := by
  apply JonesMatrix.ext
  rw [mat_mul]
  simp only [linearPolarizer, Matrix.vecMulVec_mul_vecMulVec, linearAxis_overlap,
    sub_self, Real.cos_zero, Complex.ofReal_one, one_smul]

/-- Orthogonal projection cannot amplify any input, including elliptically polarized light. -/
lemma linearPolarizer_isPassive (θ : ℝ) : (linearPolarizer θ).IsPassive := by
  intro v
  rw [linearPolarizer_smul, intensity_smul, linearAxis_intensity, mul_one]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (linearAxis θ) v) 2
  rw [mul_pow, show ‖linearAxis θ‖ ^ 2 = 1 from linearAxis_intensity θ, one_mul] at h
  exact h

/-!

## C. Malus' law

-/

/-- The signed projection amplitude is the cosine of the relative angle. -/
lemma linearPolarizer_smul_linearAxis (θ φ : ℝ) :
    linearPolarizer θ • linearAxis φ = (Real.cos (φ - θ) : ℂ) • linearAxis θ := by
  rw [linearPolarizer_smul, ← linearAxis_overlap, JonesVector.inner_eq_val,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Malus' law for a linearly polarized input of arbitrary complex amplitude. -/
lemma malus_law (θ φ : ℝ) (a : ℂ) :
    (linearPolarizer θ • (a • linearAxis φ)).intensity =
      (a • linearAxis φ).intensity * Real.cos (φ - θ) ^ 2 := by
  rw [smul_comm, linearPolarizer_smul_linearAxis, intensity_smul, intensity_smul,
    intensity_smul, linearAxis_intensity, linearAxis_intensity, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_one, mul_one]

end JonesMatrix

end Optics
