/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Velocity.Deriv
public import PhyslibAlpha.Relativity.Special.ChargedParticle.Momentum
public import Physlib.SpaceAndTime.Space.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
/-!

# The four-velocity of a particle with a given momentum

The relation between the momentum in an inertial frame and the four-velocity of Physlib.

## i. Overview

A particle of rest mass `m` with the momentum `p` in a fixed inertial frame has the four-velocity
`u = (γ, p / (m c))`, where `γ = √(1 + ‖p‖² / (m c)²)` is the Lorentz factor. This is the
dimensionless four-velocity of Physlib, a future-directed vector with Minkowski norm one, and it
is `Lorentz.Velocity.ofSpatialPart (p / (m c))`. Its time component is the Lorentz factor, and the
velocity in the frame is `c` times the spatial part divided by the time component. Every
four-velocity arises from exactly one momentum.

For a momentum that depends on the time `t` of the frame, the four-velocity changes at the rate
`(⟪dp/dt, v⟫ / (m c²), (dp/dt) / (m c))`. The proper time `τ` of the particle satisfies
`dτ/dt = 1 / γ`. Let `dp/dt` be the Lorentz force `q (E + v ⨯ B)`. Then the rate of change with
respect to the proper time is `du/dτ = (q / (m c)) (⟪E, u_s⟫, u₀ E + c u_s ⨯ B)`. Here `u₀` and
`u_s` are the time component and the spatial part of `u`. The right-hand side depends linearly on
`u` alone. It is the component form of the covariant equation of motion `m dU^μ/dτ = q F^μ_ν U^ν`
for the four-velocity `U = c u` with the dimension of a velocity, in SI units.

The declarations extend the structure `ClassicalMechanics.ChargedParticle` of
`PhyslibAlpha/ClassicalMechanics/ChargedParticle`, which holds the nonrelativistic mechanics of the
particle, and they are in its namespace.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.fourVelocity` : The four-velocity of a particle with a given
  momentum.
- `ClassicalMechanics.ChargedParticle.timeComponent_fourVelocity` : Its time component is the
  Lorentz factor.
- `ClassicalMechanics.ChargedParticle.relativisticVelocity_eq_fourVelocity` : The velocity in terms
  of the four-velocity.
- `ClassicalMechanics.ChargedParticle.fourVelocity_mass_mul_smul_spatialPart` : Every four-velocity
  is that of a momentum.
- `ClassicalMechanics.ChargedParticle.hasDerivAt_fourVelocity` : The rate of change of the
  four-velocity.
- `ClassicalMechanics.ChargedParticle.hasDerivAt_fourVelocity_lorentzForce` : The equation of motion
  under the Lorentz force in covariant form.

## iii. Table of contents

- A. The four-velocity and its components
- B. The rate of change of the four-velocity

## iv. References

* J. D. Jackson, Classical Electrodynamics, third edition, Wiley, 1999, section 11.5 for the
  four-velocity and section 11.9 for the covariant form of the Lorentz force equation, there in
  Gaussian units. [ref: jackson_1999]
-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (c : SpeedOfLight)

/-!

## A. The four-velocity and its components

-/

/-- The dimensionless four-velocity `(γ, p / (m c))` of a particle of rest mass `m` with the
momentum `p` in a fixed inertial frame, as an element of `Lorentz.Velocity 3`. -/
noncomputable def fourVelocity (p : EuclideanSpace ℝ (Fin 3)) : Lorentz.Velocity 3 :=
  Lorentz.Velocity.ofSpatialPart ((s.mass * c)⁻¹ • p)

/-- The time component `√(1 + ‖p / (m c)‖²)` of the four-velocity is the Lorentz factor. -/
lemma sqrt_one_add_norm_sq_eq_lorentzFactor (p : EuclideanSpace ℝ (Fin 3)) :
    √(1 + ‖(s.mass * c)⁻¹ • p‖ ^ 2) = s.lorentzFactor c p := by
  rw [lorentzFactor, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    inv_mul_eq_div]

/-- The time component of the four-velocity is the Lorentz factor `γ`. -/
@[simp]
lemma timeComponent_fourVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    (s.fourVelocity c p).1.timeComponent = s.lorentzFactor c p := by
  rw [fourVelocity, Lorentz.Velocity.timeComponent_ofSpatialPart,
    sqrt_one_add_norm_sq_eq_lorentzFactor]

/-- The spatial part of the four-velocity is `p / (m c)`. -/
@[simp]
lemma spatialPart_fourVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    (s.fourVelocity c p).1.spatialPart = (s.mass * c)⁻¹ • p :=
  Lorentz.Velocity.spatialPart_ofSpatialPart _

/-- The momentum is `m c` times the spatial part of the four-velocity. -/
lemma mass_mul_smul_spatialPart_fourVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    (s.mass * c) • (s.fourVelocity c p).1.spatialPart = p := by
  rw [spatialPart_fourVelocity, smul_inv_smul₀ (mul_pos s.mass_pos c.pos).ne']

/-- The velocity `p / (γ m)` is `c` times the spatial part of the four-velocity divided by its
time component. -/
lemma relativisticVelocity_eq_fourVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    s.relativisticVelocity c p =
      (c / (s.fourVelocity c p).1.timeComponent) • (s.fourVelocity c p).1.spatialPart := by
  have hm := s.mass_ne_zero
  have hc := c.pos.ne'
  have hg := s.lorentzFactor_ne_zero c p
  rw [timeComponent_fourVelocity, spatialPart_fourVelocity, smul_smul, relativisticVelocity]
  congr 1
  field_simp

/-- Every four-velocity `u` is the four-velocity of the momentum `m c u_s`, where `u_s` is its
spatial part. -/
lemma fourVelocity_mass_mul_smul_spatialPart (u : Lorentz.Velocity 3) :
    s.fourVelocity c ((s.mass * c) • u.1.spatialPart) = u := by
  rw [fourVelocity, inv_smul_smul₀ (mul_pos s.mass_pos c.pos).ne',
    Lorentz.Velocity.ofSpatialPart_spatialPart]

/-- Two momenta have the same four-velocity if and only if they are equal. -/
lemma fourVelocity_injective : Function.Injective (s.fourVelocity c) := fun p p' h => by
  rw [← s.mass_mul_smul_spatialPart_fourVelocity c p,
    ← s.mass_mul_smul_spatialPart_fourVelocity c p', h]

/-!

## B. The rate of change of the four-velocity

-/

/-- A scalar factor of the first argument moves out of the cross product. -/
private lemma smul_cross (a : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    (a • v) ⨯ₑ₃ w = a • (v ⨯ₑ₃ w) := by
  cases v using WithLp.rec with | _ v =>
  cases w using WithLp.rec with | _ w =>
  simp [WithLp.equiv_apply, WithLp.equiv_symm_apply]

/-- The cross product is perpendicular to its first argument. -/
private lemma inner_cross_left (v w : EuclideanSpace ℝ (Fin 3)) : ⟪v ⨯ₑ₃ w, v⟫_ℝ = 0 := by
  rw [real_inner_comm, Space.inner_self_cross]

/-- For a momentum `p` that depends on the time of the frame, the four-velocity changes at the
rate `(⟪dq/dt, v⟫ / (m c²), (dq/dt) / (m c))`, where `v` is the velocity. -/
lemma hasDerivAt_fourVelocity {p : ℝ → EuclideanSpace ℝ (Fin 3)} {p' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun t => (s.fourVelocity c (p t)).1)
      (Lorentz.Vector.ofTemporalComponent
          (⟪p', s.relativisticVelocity c (p t)⟫_ℝ / (s.mass * c ^ 2)) +
        Lorentz.Vector.ofSpatialComponent ((s.mass * c)⁻¹ • p')) t := by
  have hm := s.mass_ne_zero
  have hc := c.pos.ne'
  have hg := s.lorentzFactor_ne_zero c (p t)
  refine (Lorentz.Velocity.hasDerivAt_ofSpatialPart
    (HasDerivAt.const_smul (s.mass * c)⁻¹ hp)).congr_deriv ?_
  rw [Pi.smul_apply, sqrt_one_add_norm_sq_eq_lorentzFactor, relativisticVelocity,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm p']
  congr 2
  field_simp

/-- The equation of motion under the Lorentz force in covariant form. If the momentum `p` changes
at the rate `q (e + v ⨯ b)`, with the velocity `v` and the values `e` and `b` of the electric and
magnetic field at the particle, then the four-velocity `u` changes at the rate `1 / γ` times
`(q / (m c)) (⟪e, u_s⟫, u₀ e + c u_s ⨯ b)`. The factor `1 / γ` is `dτ/dt` for the proper time `τ`,
so the second factor is `du/dτ`, and it depends on the four-velocity alone. -/
lemma hasDerivAt_fourVelocity_lorentzForce {p : ℝ → EuclideanSpace ℝ (Fin 3)}
    {e b : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : HasDerivAt p (s.charge • (e + s.relativisticVelocity c (p t) ⨯ₑ₃ b)) t) :
    HasDerivAt (fun t => (s.fourVelocity c (p t)).1)
      ((s.fourVelocity c (p t)).1.timeComponent⁻¹ • (s.charge / (s.mass * c)) •
        (Lorentz.Vector.ofTemporalComponent ⟪e, (s.fourVelocity c (p t)).1.spatialPart⟫_ℝ +
          Lorentz.Vector.ofSpatialComponent ((s.fourVelocity c (p t)).1.timeComponent • e +
            (c : ℝ) • (s.fourVelocity c (p t)).1.spatialPart ⨯ₑ₃ b))) t := by
  have hm := s.mass_ne_zero
  have hc := c.pos.ne'
  have hg := s.lorentzFactor_ne_zero c (p t)
  rw [timeComponent_fourVelocity, spatialPart_fourVelocity]
  refine (s.hasDerivAt_fourVelocity c hp).congr_deriv ?_
  have hlin (a x : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
      a • (Lorentz.Vector.ofTemporalComponent x + Lorentz.Vector.ofSpatialComponent w :
        Lorentz.Vector 3) =
        Lorentz.Vector.ofTemporalComponent (a * x) + Lorentz.Vector.ofSpatialComponent (a • w) := by
    rw [smul_add, ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hlin, hlin]
  congr 2
  · rw [real_inner_smul_left, inner_add_left, inner_cross_left, add_zero,
      relativisticVelocity, real_inner_smul_right, real_inner_smul_right]
    field_simp
  · simp only [relativisticVelocity, smul_cross]
    match_scalars <;> field_simp

end ChargedParticle

end ClassicalMechanics
