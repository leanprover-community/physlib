/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.Kinematics.MagneticField
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.KineticEnergy
/-!

# The energy of a charged particle

The nonrelativistic energy and its conservation in a magnetic field and a static electric potential.

## i. Overview

The nonrelativistic energy of a particle of mass `m` and charge `q` at the position `x` with the
velocity `v` in a static electric potential `φ` is `m ‖v‖² / 2 + q φ(x)`. Two conservation laws hold
along a solution of the nonrelativistic equation of motion.

- Without an electric field the kinetic energy and the speed are constant.
- If the electric field is `-∇ φ` with a potential `φ` that does not depend on time, the energy is
  constant. The potential has to be differentiable only at the points of the path. The Coulomb
  potential of a fixed point charge is therefore included, for a path that does not meet the
  charge.

Both laws hold for any given magnetic field, also if it depends on time, because the magnetic force
does no work. Fields that satisfy Faraday's law are more special. The electric field has no curl in
both cases, and the magnetic field is then static. The fields of static potentials in
`Electromagnetism.ElectromagneticPotential.ofStaticPotentials` are of this kind.

## ii. Key results

- `ChargedParticle.potentialEnergy` : The potential energy `q φ(x)` in a static electric potential.
- `ChargedParticle.energy` : The sum of the nonrelativistic kinetic energy and the potential energy.
- `ChargedParticle.IsSolution.norm_velocity_conserved` : The speed is constant in a magnetic field
  without an electric field.
- `ChargedParticle.IsSolution.energy_conserved` : The energy is constant in a magnetic field and a
  static electric potential.
- `ChargedParticle.IsSolution.energy_conserved_ofStaticPotentials` : The energy is constant in the
  fields of a static scalar potential and a static vector potential.

## iii. Table of contents

- A. The potential energy
- B. The energy
- C. Motion in a magnetic field
- D. Motion in a magnetic field and a static electric potential

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  equation (3.1.2) on page 23, for the kinetic energy in a magnetic field, and section 3.9.1,
  equation (3.9.6) on page 66, for the energy in static fields. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism

namespace ChargedParticle

variable (S : ChargedParticle)

/-!

## A. The potential energy

-/

/-- The potential energy `q φ(x)` of a particle of charge `q` at the position `x` in the static
electric potential `φ`. -/
def potentialEnergy (φ : Space → ℝ) (x : Space) : ℝ := S.charge * φ x

/-- The potential energy is a differentiable function of time along a differentiable path, if the
potential is differentiable at the points of the path. -/
lemma differentiable_potentialEnergy {φ : Space → ℝ} {x : Time → Space}
    (hφ : ∀ t, DifferentiableAt ℝ φ (x t)) (hx : Differentiable ℝ x) :
    Differentiable ℝ fun t => S.potentialEnergy φ (x t) :=
  fun t => ((hφ t).comp t (hx t)).const_mul _

/-- The potential energy in the static electric potential `φ` changes at the rate `q ⟪∇ φ, v⟫` along
a path with the velocity `v`, for a particle of charge `q`. -/
lemma deriv_potentialEnergy {φ : Space → ℝ} {x : Time → Space} {t : Time}
    (hφ : DifferentiableAt ℝ φ (x t)) (hx : Differentiable ℝ x) :
    ∂ₜ (fun t => S.potentialEnergy φ (x t)) t = S.charge * ⟪∇ φ (x t), ∂ₜᵥ x t⟫_ℝ := by
  have hφx : DifferentiableAt ℝ (fun t => φ (x t)) t := hφ.comp t (hx t)
  simp only [potentialEnergy, mul_comm S.charge]
  rw [Time.deriv_mul_const _ _ hφx, Time.deriv_eq, fderiv_fun_comp t hφ (hx t),
    ContinuousLinearMap.comp_apply, ← Time.deriv_eq, Space.fderiv_eq_sum_deriv,
    Space.grad_inner_eq]
  simp only [smul_eq_mul, derivVec_space hx, deriv_space hx]

/-!

## B. The energy

-/

/-- The nonrelativistic energy `m ‖v‖² / 2 + q φ(x)` of a particle of mass `m` and charge `q` at the
position `x` with the velocity `v` in the static electric potential `φ`. -/
noncomputable def energy (φ : Space → ℝ) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  S.kineticEnergy v + S.potentialEnergy φ x

/-- A differentiable real function of time is constant if its derivative vanishes. -/
private lemma eq_of_deriv_eq_zero {W : Time → ℝ} (hW : Differentiable ℝ W)
    (h : ∀ t, ∂ₜ W t = 0) (t t' : Time) : W t = W t' := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hW (fun t => ?_) t t'
  ext s
  rw [s.eq_one_smul, map_smul, ← Time.deriv_eq, h]
  simp

namespace IsSolution

variable {S : ChargedParticle} {E : ElectricField} {B : MagneticField} {φ : Space → ℝ}
  {x : Time → Space}

/-!

## C. Motion in a magnetic field

-/

/-- The kinetic energy is constant along a solution of the equation of motion in a magnetic field
without an electric field. -/
lemma kineticEnergy_conserved (h : S.IsSolution 0 B x) (t t' : Time) :
    S.kineticEnergy (∂ₜᵥ x t) = S.kineticEnergy (∂ₜᵥ x t') :=
  eq_of_deriv_eq_zero h.differentiable_kineticEnergy
    (fun t => by simp [h.deriv_kineticEnergy]) t t'

/-- The speed is constant along a solution of the equation of motion in a magnetic field without an
electric field. -/
lemma norm_velocity_conserved (h : S.IsSolution 0 B x) (t t' : Time) :
    ‖∂ₜᵥ x t‖ = ‖∂ₜᵥ x t'‖ :=
  (S.kineticEnergy_eq_iff _ _).mp (h.kineticEnergy_conserved t t')

/-!

## D. Motion in a magnetic field and a static electric potential

-/

/-- The energy in a static electric potential is a differentiable function of time along a solution
of the equation of motion, if the potential is differentiable at the points of the path. The
potential need not be that of the electric field. -/
lemma differentiable_energy (hφ : ∀ t, DifferentiableAt ℝ φ (x t)) (h : S.IsSolution E B x) :
    Differentiable ℝ fun t => S.energy φ (x t) (∂ₜᵥ x t) :=
  h.differentiable_kineticEnergy.add (S.differentiable_potentialEnergy hφ h.differentiable_position)

/-- The energy in the static electric potential `φ` has zero rate of change along a solution of the
equation of motion in the electric field `-∇ φ` and any given magnetic field. -/
lemma deriv_energy_eq_zero (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : S.IsSolution (fun _ => -∇ φ) B x) (t : Time) :
    ∂ₜ (fun t => S.energy φ (x t) (∂ₜᵥ x t)) t = 0 := by
  simp only [energy]
  rw [Time.deriv_add _ _ (h.differentiable_kineticEnergy t)
      (S.differentiable_potentialEnergy hφ h.differentiable_position t),
    h.deriv_kineticEnergy, S.deriv_potentialEnergy (hφ t) h.differentiable_position, Pi.neg_apply,
    inner_neg_left]
  ring

/-- The energy in the static electric potential `φ` is constant along a solution of the equation of
motion in the electric field `-∇ φ` and any given magnetic field. -/
lemma energy_conserved (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : S.IsSolution (fun _ => -∇ φ) B x) (t t' : Time) :
    S.energy φ (x t) (∂ₜᵥ x t) = S.energy φ (x t') (∂ₜᵥ x t') :=
  eq_of_deriv_eq_zero (h.differentiable_energy hφ) (h.deriv_energy_eq_zero hφ) t t'

/-- The energy in the static electric potential `φ` is constant along a solution of the equation of
motion in the electric and magnetic fields of the static scalar potential `φ` and the static vector
potential `A`. -/
lemma energy_conserved_ofStaticPotentials {c : SpeedOfLight} {A : Space → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ t, DifferentiableAt ℝ φ (x t))
    (h : S.IsSolution ((ElectromagneticPotential.ofStaticPotentials c φ A).electricField c)
      ((ElectromagneticPotential.ofStaticPotentials c φ A).magneticField c) x) (t t' : Time) :
    S.energy φ (x t) (∂ₜᵥ x t) = S.energy φ (x t') (∂ₜᵥ x t') := by
  rw [ElectromagneticPotential.ofStaticPotentials_electricField] at h
  exact h.energy_conserved hφ t t'

end IsSolution

end ChargedParticle

end ClassicalMechanics
