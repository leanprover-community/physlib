/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Trajectory
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.Gyrofrequency
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# Charged particle motion in a uniform magnetic field

The helical motion about a guiding center and its drift under a constant force.

## i. Overview

A particle moves in a uniform and constant magnetic field `B b`, where `b` is a unit vector, under
the additional action of a constant force `G`. The force may combine a uniform electric field with
gravity, and `G = q E` for an electric field alone. With the gyrofrequency `Ω = q B / m`, Newton's
equation reads `dv/dt = G / m + Ω v ⨯ b`.

The motion is the superposition of a uniform acceleration along the field, a constant drift with
velocity `G ⨯ b / (q B)` across the field, and a rotation about the field through the angle `-Ω t`.
For an electric field the drift velocity is `E ⨯ b / B`, which does not depend on the particle.
For other forces the drift depends on the charge, and opposite charges drift in opposite directions.

The gyrocenter `x + v ⨯ b / Ω` is the guiding center of this motion. It moves with the parallel
velocity and the drift velocity, and the distance of the particle from it is the gyroradius.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.uniformFieldForce` : The constant force together with the
  magnetic force.
- `ClassicalMechanics.ChargedParticle.driftVelocity` : The drift velocity.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.derivVec_gyrocenter` : The velocity of the
  gyrocenter.
- `ClassicalMechanics.ChargedParticle.norm_gyrocenter_vsub` : The distance from the particle to the
  gyrocenter.
- `ClassicalMechanics.ChargedParticle.uniformFieldPosition_isTrajectory` : The explicit solution
  satisfies Newton's equation.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.eq_uniformFieldPosition` : Every solution is the
  explicit one.
- `ClassicalMechanics.ChargedParticle.uniformFieldVelocity_add_gyroperiod` : Without a force along
  the magnetic field the velocity is periodic with the gyroperiod.
- `ClassicalMechanics.ChargedParticle.uniformFieldDisplacement_add_gyroperiod` : Without a constant
  force the displacement in one gyroperiod is along the magnetic field.
- `ClassicalMechanics.ChargedParticle.IsTrajectory.eq_of_fieldStrength_zero` : The motion without a
  magnetic field.

## iii. Table of contents

- A. The force and the drift velocity
- B. The gyrocenter
- C. The explicit solution
  - C.1. The velocity
  - C.2. The position
- D. Uniqueness
- E. Periodicity
- F. Motion without a magnetic field

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 3.1,
  pages 22 to 25, for the helical motion in a uniform magnetic field, and section 3.2, pages 25 to
  30, for the motion in uniform electric and magnetic fields: equation (3.2.8) on page 26 for the
  E × B drift, equation (3.2.9) on page 26 for the gyration in the drifting frame, and equation
  (3.2.11) on page 30 for the drift under a general force. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Time Space InnerProductSpace Electromagnetism Matrix

namespace ChargedParticle

variable (s : ChargedParticle) (G b : EuclideanSpace ℝ (Fin 3)) (B : ℝ)

/-!

## A. The force and the drift velocity

-/

/-- The force on the particle `s` in the uniform magnetic field `B b` under the additional
constant force `G`. -/
noncomputable def uniformFieldForce (_ : Time) (_ : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := G + (s.charge * B) • (v ⨯ₑ₃ b)

/-- In the uniform electric field `E` and the uniform magnetic field `B b` the Lorentz force is the
uniform-field force with the constant force `G = q E`. -/
lemma lorentzForce_eq_uniformFieldForce (E : EuclideanSpace ℝ (Fin 3)) :
    s.lorentzForce (fun _ _ => E) (fun _ _ => B • b) =
      s.uniformFieldForce (s.charge • E) b B := by
  funext t x v
  rw [lorentzForce, uniformFieldForce, cross_smul_right, smul_add, smul_smul]

/-- In the uniform magnetic field `B b` without an electric field the Lorentz force is the
uniform-field force without an additional constant force. -/
lemma lorentzForce_zero_eq_uniformFieldForce :
    s.lorentzForce 0 (fun _ _ => B • b) = s.uniformFieldForce 0 b B := by
  have h := s.lorentzForce_eq_uniformFieldForce b B 0
  rw [smul_zero] at h
  exact h

/-- The drift velocity `G ⨯ b / (q B)` of a particle under a constant force `G` in the uniform
magnetic field `B b`. -/
noncomputable def driftVelocity : EuclideanSpace ℝ (Fin 3) := (s.charge * B)⁻¹ • (G ⨯ₑ₃ b)

/-- The drift velocity in an electric field does not depend on the charge or the mass of the
particle. -/
lemma driftVelocity_charge_smul (hq : s.charge ≠ 0) (E : EuclideanSpace ℝ (Fin 3)) :
    s.driftVelocity (s.charge • E) b B = B⁻¹ • (E ⨯ₑ₃ b) := by
  rw [driftVelocity, cross_smul_left, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hq, one_mul]

/-- There is no drift without a constant force. -/
@[simp]
lemma driftVelocity_zero : s.driftVelocity 0 b B = 0 := by
  simp [driftVelocity]

/-- Opposite charges drift in opposite directions under a force that does not depend on the
charge. -/
lemma driftVelocity_chargeConjugate :
    s.chargeConjugate.driftVelocity G b B = -s.driftVelocity G b B := by
  simp [driftVelocity, inv_neg]

/-- The drift velocity is perpendicular to the magnetic field. -/
lemma inner_driftVelocity_eq_zero : ⟪s.driftVelocity G b B, b⟫_ℝ = 0 := by
  rw [driftVelocity, real_inner_smul_left, inner_cross_right_self, mul_zero]

variable {s G b B} {x : Time → Space}

/-- The acceleration `dv/dt = G / m + Ω v ⨯ b` along a trajectory in the uniform magnetic field
`B b` under the constant force `G`, with the gyrofrequency `Ω`. -/
lemma IsTrajectory.deriv_derivVec_uniformFieldForce
    (h : s.IsTrajectory (s.uniformFieldForce G b B) x) (t : Time) :
    ∂ₜ (∂ₜᵥ x) t = s.mass⁻¹ • G + s.gyrofrequency B • (∂ₜᵥ x t ⨯ₑ₃ b) := by
  rw [← inv_smul_smul₀ s.mass_ne_zero (∂ₜ (∂ₜᵥ x) t), h.newton_second_law, uniformFieldForce,
    smul_add, smul_smul, gyrofrequency_eq, inv_mul_eq_div]

/-!

## B. The gyrocenter

-/

variable (s b B) in
/-- The gyrocenter `x + v ⨯ b / Ω` of a particle at position `x` with velocity `v` in the uniform
magnetic field `B b`, where `b` is the unit vector along the field and `Ω = q B / m` is the
gyrofrequency. It is the guiding center of the motion in a uniform field. -/
noncomputable def gyrocenter (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : Space :=
  (s.gyrofrequency B)⁻¹ • (v ⨯ₑ₃ b) +ᵥ x

/-- The distance from a particle to its gyrocenter is the gyroradius formed with the part of the
velocity perpendicular to the magnetic field. -/
lemma norm_gyrocenter_vsub (hb : ‖b‖ = 1) (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖s.gyrocenter b B x v -ᵥ x‖ = s.gyroradius B ‖v - ⟪v, b⟫_ℝ • b‖ := by
  rw [gyrocenter, vadd_vsub, norm_smul, norm_inv, Real.norm_eq_abs, norm_cross_of_norm_eq_one hb,
    gyroradius, inv_mul_eq_div]

/-- The velocity of the gyrocenter is the sum of the parallel velocity of the particle and the drift
velocity. -/
lemma IsTrajectory.derivVec_gyrocenter (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : s.IsTrajectory (s.uniformFieldForce G b B) x) (t : Time) :
    ∂ₜᵥ (fun t => s.gyrocenter b B (x t) (∂ₜᵥ x t)) t =
      ⟪∂ₜᵥ x t, b⟫_ℝ • b + s.driftVelocity G b B := by
  have hΩ := s.gyrofrequency_ne_zero hq hB
  have hv := h.differentiable_velocity
  have hc : Differentiable ℝ fun t => ∂ₜᵥ x t ⨯ₑ₃ b :=
    differentiable_fun_cross hv (differentiable_const b)
  have hs : Differentiable ℝ fun t => (s.gyrofrequency B)⁻¹ • (∂ₜᵥ x t ⨯ₑ₃ b) :=
    hc.fun_const_smul _
  have hds : ∂ₜ (fun t => (s.gyrofrequency B)⁻¹ • (∂ₜᵥ x t ⨯ₑ₃ b)) t =
      (s.gyrofrequency B)⁻¹ • (∂ₜ (∂ₜᵥ x) t ⨯ₑ₃ b) :=
    (deriv_smul _ _ hc).trans (congrArg _ (Space.time_deriv_cross_const hv b t))
  refine (derivVec_vadd hs h.differentiable_position t).trans ?_
  rw [hds, h.deriv_derivVec_uniformFieldForce, cross_add_left, cross_smul_left,
    cross_smul_left, cross_cross_of_norm_eq_one hb, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hΩ, one_smul, driftVelocity]
  have hcoef : (s.gyrofrequency B)⁻¹ * s.mass⁻¹ = (s.charge * B)⁻¹ := by
    rw [← mul_inv, mul_comm, mass_mul_gyrofrequency]
  rw [hcoef]
  abel

/-!

## C. The explicit solution

### C.1. The velocity

-/

variable (s G b B) in
/-- The part of the initial velocity `v₀` that rotates. It is perpendicular to the magnetic field
and is measured relative to the drift velocity. -/
noncomputable def gyrationVelocity (v₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v₀ - ⟪v₀, b⟫_ℝ • b - s.driftVelocity G b B

/-- The rotating part of the velocity is perpendicular to the magnetic field. -/
lemma inner_gyrationVelocity_eq_zero (hb : ‖b‖ = 1) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ⟪s.gyrationVelocity G b B v₀, b⟫_ℝ = 0 := by
  rw [gyrationVelocity, inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hb, inner_driftVelocity_eq_zero]
  ring

variable (s G b B) in
/-- The velocity at time `t` of a particle with velocity `v₀` at time zero in the uniform magnetic
field `B b` under the constant force `G`. It consists of the accelerated parallel velocity, the
drift velocity and a rotating part. -/
noncomputable def uniformFieldVelocity (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (⟪v₀, b⟫_ℝ + ⟪G, b⟫_ℝ / s.mass * t) • b + s.driftVelocity G b B +
    (Real.cos (s.gyrofrequency B * t) • s.gyrationVelocity G b B v₀ +
      Real.sin (s.gyrofrequency B * t) • (s.gyrationVelocity G b B v₀ ⨯ₑ₃ b))

/-- The explicit velocity has the prescribed value at time zero. -/
@[simp]
lemma uniformFieldVelocity_zero (v₀ : EuclideanSpace ℝ (Fin 3)) :
    s.uniformFieldVelocity G b B v₀ 0 = v₀ := by
  simp [uniformFieldVelocity, gyrationVelocity]

/-- The gyrofrequency times the cross product of the drift velocity with the field direction
balances the perpendicular part of the constant force. -/
lemma gyrofrequency_smul_driftVelocity_cross (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0) :
    s.gyrofrequency B • (s.driftVelocity G b B ⨯ₑ₃ b) =
      (⟪G, b⟫_ℝ / s.mass) • b - s.mass⁻¹ • G := by
  have hcoef : s.gyrofrequency B * (s.charge * B)⁻¹ = s.mass⁻¹ := by
    rw [← mass_mul_gyrofrequency, mul_inv, ← mul_assoc, mul_comm _ s.mass⁻¹, mul_assoc,
      mul_inv_cancel₀ (s.gyrofrequency_ne_zero hq hB), mul_one]
  rw [driftVelocity, cross_smul_left, cross_cross_of_norm_eq_one hb, smul_smul, hcoef,
    smul_sub, smul_smul, inv_mul_eq_div]

/-- The explicit velocity satisfies Newton's equation `dv/dt = G / m + Ω v ⨯ b`. -/
lemma hasDerivAt_uniformFieldVelocity (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (s.uniformFieldVelocity G b B v₀)
      (s.mass⁻¹ • G + s.gyrofrequency B • (s.uniformFieldVelocity G b B v₀ t ⨯ₑ₃ b)) t := by
  set Ω := s.gyrofrequency B with hΩ
  set w := s.gyrationVelocity G b B v₀ with hw
  have hlin : HasDerivAt (fun t => ⟪v₀, b⟫_ℝ + ⟪G, b⟫_ℝ / s.mass * t) (⟪G, b⟫_ℝ / s.mass) t := by
    simpa using ((hasDerivAt_id t).const_mul (⟪G, b⟫_ℝ / s.mass)).const_add ⟪v₀, b⟫_ℝ
  have hphase : HasDerivAt (fun t => Ω * t) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  have hd := ((hlin.smul_const b).add_const (s.driftVelocity G b B)).add
    ((hphase.cos.smul_const w).add (hphase.sin.smul_const (w ⨯ₑ₃ b)))
  refine hd.congr_deriv ?_
  have hwb : (w ⨯ₑ₃ b) ⨯ₑ₃ b = -w := by
    rw [cross_cross_of_norm_eq_one hb, hw, inner_gyrationVelocity_eq_zero hb, zero_smul,
      zero_sub]
  rw [uniformFieldVelocity, ← hΩ, ← hw, cross_add_left, cross_add_left, cross_add_left,
    cross_smul_left, cross_smul_left, cross_smul_left, hwb, cross_self_eq_zero, smul_zero,
    zero_add, smul_add, hΩ, gyrofrequency_smul_driftVelocity_cross hb hq hB]
  module

/-!

### C.2. The position

-/

variable (s G b B) in
/-- The displacement from the initial position after time `t` of a particle with velocity `v₀` at
time zero in the uniform magnetic field `B b` under the constant force `G`. -/
noncomputable def uniformFieldDisplacement (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (⟪v₀, b⟫_ℝ * t + ⟪G, b⟫_ℝ / s.mass * (t ^ 2 / 2)) • b + t • s.driftVelocity G b B +
    ((Real.sin (s.gyrofrequency B * t) / s.gyrofrequency B) • s.gyrationVelocity G b B v₀ +
      ((1 - Real.cos (s.gyrofrequency B * t)) / s.gyrofrequency B) •
        (s.gyrationVelocity G b B v₀ ⨯ₑ₃ b))

/-- The explicit displacement vanishes at time zero. -/
@[simp]
lemma uniformFieldDisplacement_zero (v₀ : EuclideanSpace ℝ (Fin 3)) :
    s.uniformFieldDisplacement G b B v₀ 0 = 0 := by
  simp [uniformFieldDisplacement]

/-- The derivative of the explicit displacement is the explicit velocity. -/
lemma hasDerivAt_uniformFieldDisplacement (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (s.uniformFieldDisplacement G b B v₀) (s.uniformFieldVelocity G b B v₀ t) t := by
  have hΩ := s.gyrofrequency_ne_zero hq hB
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have hlin : HasDerivAt (fun t => ⟪v₀, b⟫_ℝ * t + ⟪G, b⟫_ℝ / s.mass * (t ^ 2 / 2))
      (⟪v₀, b⟫_ℝ + ⟪G, b⟫_ℝ / s.mass * t) t := by
    simpa using ((hasDerivAt_id t).const_mul ⟪v₀, b⟫_ℝ).fun_add (hsq.const_mul (⟪G, b⟫_ℝ / s.mass))
  have hphase : HasDerivAt (fun t => s.gyrofrequency B * t) (s.gyrofrequency B) t := by
    simpa using (hasDerivAt_id t).const_mul (s.gyrofrequency B)
  have hsin := hphase.sin.div_const (s.gyrofrequency B)
  have hcos := (hphase.cos.const_sub 1).div_const (s.gyrofrequency B)
  rw [mul_div_cancel_right₀ _ hΩ] at hsin
  rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hΩ] at hcos
  have hd := ((hlin.smul_const b).add ((hasDerivAt_id t).smul_const (s.driftVelocity G b B))).add
    ((hsin.smul_const (s.gyrationVelocity G b B v₀)).add
      (hcos.smul_const (s.gyrationVelocity G b B v₀ ⨯ₑ₃ b)))
  rw [one_smul] at hd
  exact hd

variable (s G b B) in
/-- The trajectory of a particle with position `x₀` and velocity `v₀` at time zero in the uniform
magnetic field `B b` under the constant force `G`. -/
noncomputable def uniformFieldPosition (x₀ : Space) (v₀ : EuclideanSpace ℝ (Fin 3)) (t : Time) :
    Space := s.uniformFieldDisplacement G b B v₀ t.val +ᵥ x₀

/-- The explicit trajectory has the prescribed position at time zero. -/
@[simp]
lemma uniformFieldPosition_zero (x₀ : Space) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    s.uniformFieldPosition G b B x₀ v₀ 0 = x₀ := by
  simp [uniformFieldPosition]

/-- The velocity along the explicit trajectory is the explicit velocity. -/
lemma derivVec_uniformFieldPosition (hq : s.charge ≠ 0) (hB : B ≠ 0) (x₀ : Space)
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∂ₜᵥ (s.uniformFieldPosition G b B x₀ v₀) =
      fun t => s.uniformFieldVelocity G b B v₀ t.val := by
  funext t
  rw [derivVec_eq_fderiv_vsub _ x₀]
  simp only [uniformFieldPosition, vadd_vsub]
  exact deriv_comp_val (hasDerivAt_uniformFieldDisplacement hq hB v₀ t.val)

/-- The explicit trajectory satisfies Newton's equation. -/
lemma uniformFieldPosition_isTrajectory (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (x₀ : Space) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    s.IsTrajectory (s.uniformFieldForce G b B) (s.uniformFieldPosition G b B x₀ v₀) where
  differentiable_position := by
    have hd : Differentiable ℝ (s.uniformFieldDisplacement G b B v₀) := fun t =>
      (hasDerivAt_uniformFieldDisplacement hq hB v₀ t).differentiableAt
    exact (Space.vadd_differentiable x₀).comp (hd.comp Time.val_differentiable)
  differentiable_velocity := by
    rw [derivVec_uniformFieldPosition hq hB]
    have hd : Differentiable ℝ (s.uniformFieldVelocity G b B v₀) := fun t =>
      (hasDerivAt_uniformFieldVelocity hb hq hB v₀ t).differentiableAt
    exact hd.comp Time.val_differentiable
  newton_second_law t := by
    rw [derivVec_uniformFieldPosition hq hB,
      deriv_comp_val (hasDerivAt_uniformFieldVelocity hb hq hB v₀ t.val), smul_add,
      smul_inv_smul₀ s.mass_ne_zero, smul_smul, mass_mul_gyrofrequency, uniformFieldForce]

/-!

## D. Uniqueness

-/

/-- Two trajectories in the same uniform magnetic field and under the same constant force agree if
their positions and velocities agree at one time. The difference of the velocities rotates about
the field and therefore has constant length. -/
lemma IsTrajectory.eq_of_eq_of_derivVec_eq {y : Time → Space}
    (hx : s.IsTrajectory (s.uniformFieldForce G b B) x)
    (hy : s.IsTrajectory (s.uniformFieldForce G b B) y) {t₀ : Time} (hpos : x t₀ = y t₀)
    (hvel : ∂ₜᵥ x t₀ = ∂ₜᵥ y t₀) : x = y := by
  have hvx := hx.differentiable_velocity
  have hvy := hy.differentiable_velocity
  set d : Time → EuclideanSpace ℝ (Fin 3) := fun t => ∂ₜᵥ x t - ∂ₜᵥ y t with hd
  have hdd : Differentiable ℝ d := hvx.sub hvy
  have hderiv (t : Time) : ∂ₜ d t = s.gyrofrequency B • (d t ⨯ₑ₃ b) := by
    rw [Time.deriv_eq, hd, fderiv_fun_sub (hvx t) (hvy t), _root_.sub_apply, ← Time.deriv_eq,
      ← Time.deriv_eq, hx.deriv_derivVec_uniformFieldForce, hy.deriv_derivVec_uniformFieldForce,
      cross_sub_left, smul_sub]
    abel
  have hnorm (t : Time) : ⟪d t, d t⟫_ℝ = ⟪d t₀, d t₀⟫_ℝ := by
    refine Time.eq_of_deriv_eq_zero (hdd.inner ℝ hdd) (fun t => ?_) t t₀
    rw [Time.deriv_inner (hdd t) (hdd t), hderiv, real_inner_smul_right, real_inner_smul_left,
      inner_cross_left_self, inner_self_cross]
    simp
  have hzero (t : Time) : ∂ₜᵥ x t = ∂ₜᵥ y t := by
    have h0 : d t₀ = 0 := sub_eq_zero.mpr hvel
    have ht := hnorm t
    rw [h0, inner_zero_left, inner_self_eq_zero] at ht
    exact sub_eq_zero.mp ht
  have hsx : Differentiable ℝ fun t => x t -ᵥ x t₀ :=
    (Space.vsub_differentiable _).comp hx.differentiable_position
  have hsy : Differentiable ℝ fun t => y t -ᵥ x t₀ :=
    (Space.vsub_differentiable _).comp hy.differentiable_position
  funext t
  have hconst := Time.eq_of_deriv_eq_zero (hsx.sub hsy) (fun t => ?_) t t₀
  · simpa [hpos, sub_eq_zero] using hconst
  · have hsub : ∂ₜ ((fun t => x t -ᵥ x t₀) - fun t => y t -ᵥ x t₀) t = ∂ₜᵥ x t - ∂ₜᵥ y t := by
      rw [Time.deriv_eq, fderiv_sub (hsx t) (hsy t), _root_.sub_apply,
        derivVec_eq_fderiv_vsub x (x t₀), derivVec_eq_fderiv_vsub y (x t₀)]
    rw [hsub, hzero, sub_self]

/-- Every trajectory in a uniform magnetic field under a constant force is the explicit one
determined by its position and velocity at time zero. -/
lemma IsTrajectory.eq_uniformFieldPosition (hb : ‖b‖ = 1) (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (h : s.IsTrajectory (s.uniformFieldForce G b B) x) :
    x = s.uniformFieldPosition G b B (x 0) (∂ₜᵥ x 0) := by
  refine h.eq_of_eq_of_derivVec_eq (t₀ := 0) (uniformFieldPosition_isTrajectory hb hq hB _ _) ?_ ?_
  · rw [uniformFieldPosition_zero]
  · rw [derivVec_uniformFieldPosition hq hB]
    simp

/-!

## E. Periodicity

-/

/-- Without a force along the magnetic field the velocity is periodic with the gyroperiod. -/
lemma uniformFieldVelocity_add_gyroperiod (hq : s.charge ≠ 0) (hB : B ≠ 0) (hG : ⟪G, b⟫_ℝ = 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    s.uniformFieldVelocity G b B v₀ (t + s.gyroperiod B) = s.uniformFieldVelocity G b B v₀ t := by
  simp only [uniformFieldVelocity, hG, zero_div, zero_mul, add_zero, mul_add]
  rcases s.gyrofrequency_mul_gyroperiod hq hB with h | h
  · rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [h, ← sub_eq_add_neg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- The displacement in one gyroperiod is along the magnetic field if there is no other force. -/
lemma uniformFieldDisplacement_add_gyroperiod (hq : s.charge ≠ 0) (hB : B ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    s.uniformFieldDisplacement 0 b B v₀ (t + s.gyroperiod B) =
      s.uniformFieldDisplacement 0 b B v₀ t + (⟪v₀, b⟫_ℝ * s.gyroperiod B) • b := by
  have htrig : Real.cos (s.gyrofrequency B * (t + s.gyroperiod B)) =
        Real.cos (s.gyrofrequency B * t) ∧
      Real.sin (s.gyrofrequency B * (t + s.gyroperiod B)) =
        Real.sin (s.gyrofrequency B * t) := by
    rw [mul_add]
    rcases s.gyrofrequency_mul_gyroperiod hq hB with h | h
    · rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
    · rw [h, ← sub_eq_add_neg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
      exact ⟨rfl, rfl⟩
  simp only [uniformFieldDisplacement, driftVelocity_zero, htrig.1, htrig.2, inner_zero_left,
    zero_div, zero_mul, add_zero, smul_zero]
  module

/-!

## F. Motion without a magnetic field

-/

/-- Without a magnetic field, that is with the field strength `B = 0`, a particle under a constant
force moves with uniform acceleration. The formulas with the gyrofrequency do not cover this case.
-/
lemma IsTrajectory.eq_of_fieldStrength_zero (h : s.IsTrajectory (s.uniformFieldForce G b 0) x) :
    x = fun t => (t.val • ∂ₜᵥ x 0 + (t.val ^ 2 / 2) • s.mass⁻¹ • G) +ᵥ x 0 := by
  set v₀ := ∂ₜᵥ x 0 with hv₀
  have hsq (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have hpos (t : ℝ) : HasDerivAt (fun t : ℝ => t • v₀ + (t ^ 2 / 2) • s.mass⁻¹ • G)
      (v₀ + t • s.mass⁻¹ • G) t := by
    have hd := ((hasDerivAt_id t).smul_const v₀).fun_add ((hsq t).smul_const (s.mass⁻¹ • G))
    rw [one_smul] at hd
    exact hd
  have hvel (t : ℝ) : HasDerivAt (fun t : ℝ => v₀ + t • s.mass⁻¹ • G) (s.mass⁻¹ • G) t := by
    have hd := ((hasDerivAt_id t).smul_const (s.mass⁻¹ • G)).const_add v₀
    rw [one_smul] at hd
    exact hd
  have hderiv : ∂ₜᵥ (fun t : Time => (t.val • v₀ + (t.val ^ 2 / 2) • s.mass⁻¹ • G) +ᵥ x 0) =
      fun t => v₀ + t.val • s.mass⁻¹ • G := by
    funext t
    rw [derivVec_eq_fderiv_vsub _ (x 0)]
    simp only [vadd_vsub]
    exact deriv_comp_val (hpos t.val)
  refine h.eq_of_eq_of_derivVec_eq (t₀ := 0) ⟨?_, ?_, fun t => ?_⟩ (by simp)
    (by simp [hderiv, ← hv₀])
  · have hd : Differentiable ℝ fun t : ℝ => t • v₀ + (t ^ 2 / 2) • s.mass⁻¹ • G :=
      fun t => (hpos t).differentiableAt
    exact (Space.vadd_differentiable (x 0)).comp (hd.comp Time.val_differentiable)
  · rw [hderiv]
    have hd : Differentiable ℝ fun t : ℝ => v₀ + t • s.mass⁻¹ • G :=
      fun t => (hvel t).differentiableAt
    exact hd.comp Time.val_differentiable
  · rw [hderiv, deriv_comp_val (hvel t.val), smul_inv_smul₀ s.mass_ne_zero, uniformFieldForce,
      mul_zero, zero_smul, add_zero]

end ChargedParticle

end ClassicalMechanics
