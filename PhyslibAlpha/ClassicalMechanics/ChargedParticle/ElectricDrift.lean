/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.LorentzForce
public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The electric drift

The drift velocity of charged particles in crossed electric and magnetic fields.

## i. Overview

In a uniform electric field `E` and a uniform magnetic field `B` charged particles drift with the
velocity `E ⨯ B / ‖B‖²`, in SI units, on top of their gyration and their motion along the magnetic
field. This is the electric drift, also called the E × B drift. It is the same for all particles,
whatever their charge and mass. The electrons and ions of a plasma therefore drift together, and in
a neutral plasma the drift carries no current.

The drift velocity is the velocity perpendicular to the magnetic field at which the magnetic force
balances the electric force perpendicular to the magnetic field.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.electricDrift` : The electric drift velocity.
- `ClassicalMechanics.ChargedParticle.lorentzForce_electricDrift_eq_zero` : In perpendicular fields
  there is no force on a particle that moves with the drift velocity.

## iii. Table of contents

- A. The drift velocity
- B. The balance of the electric and magnetic forces

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.2,
  equations (3.2.8) and (3.2.9) on page 26. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics.ChargedParticle

open Space InnerProductSpace Matrix

variable (E B : EuclideanSpace ℝ (Fin 3))

/-!

## A. The drift velocity

-/

/-- The electric drift velocity `E ⨯ B / ‖B‖²`, in SI units, of charged particles in the electric
field `E` and the magnetic field `B`. It is also called the E × B drift velocity. The value without
a magnetic field is zero by convention. -/
noncomputable def electricDrift : EuclideanSpace ℝ (Fin 3) := (‖B‖ ^ 2)⁻¹ • (E ⨯ₑ₃ B)

/-- There is no electric drift without an electric field. -/
@[simp]
lemma electricDrift_zero_left : electricDrift 0 B = 0 := by simp [electricDrift]

@[simp]
lemma electricDrift_zero_right : electricDrift E 0 = 0 := by simp [electricDrift]

/-- The electric drift velocity is perpendicular to the magnetic field. -/
lemma inner_electricDrift_eq_zero : ⟪electricDrift E B, B⟫_ℝ = 0 := by
  rw [electricDrift, real_inner_smul_left, inner_cross_right_self, mul_zero]

/-!

## B. The balance of the electric and magnetic forces

-/

variable {E B}

/-- At the electric drift velocity the magnetic force balances the electric force perpendicular to
the magnetic field. -/
lemma electricDrift_cross (hB : B ≠ 0) :
    electricDrift E B ⨯ₑ₃ B = -(ℝ ∙ B)ᗮ.starProjection E := by
  rw [electricDrift, cross_smul_left, cross_cross_right_self, smul_neg,
    inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB))]

/-- In perpendicular electric and magnetic fields there is no force on a charged particle that moves
with the electric drift velocity. -/
lemma lorentzForce_electricDrift_eq_zero (S : ChargedParticle) (hB : B ≠ 0) (hEB : ⟪E, B⟫_ℝ = 0)
    (t : Time) (x : Space) :
    S.lorentzForce (fun _ _ => E) (fun _ _ => B) t x (electricDrift E B) = 0 := by
  rw [lorentzForce, electricDrift_cross hB, Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hEB), add_neg_cancel, smul_zero]

end ClassicalMechanics.ChargedParticle
