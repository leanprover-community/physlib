/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Pablo Varasa
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# Scattering off a perfectly rigid sphere

The cross sections for elastic scattering of a point particle off a fixed, perfectly rigid sphere.

## i. Overview

A point particle moves freely until it strikes a fixed, impenetrable sphere of radius `R`. We take
the sphere to be smooth and the collision to be elastic, so that at the point of contact the
component of the velocity along the outward normal is reversed and the tangential component is
unchanged. From this law of reflection we derive the relation `b = R cos (χ / 2)` between the impact
parameter `b` and the scattering angle `χ`, and show that it is one-to-one. The standard formula for
the cross section of axially symmetric scattering then gives the differential cross section
`R² / 4`, which is isotropic, and the total cross section `π R²`.

## ii. Key results

- `RigidSphere` : a rigid sphere, given by its radius.
- `RigidSphere.reflectedVelocity` : the velocity after the collision.
- `RigidSphere.impactParameter` : the distance from the centre of the sphere to the incoming line.
- `RigidSphere.scatteringAngle` : the angle between the velocities before and after the collision.
- `RigidSphere.impactParameter_eq_impactParameterOfAngle` : the relation `b = R cos (χ / 2)`.
- `RigidSphere.bijOn_impactParameterOfAngle` : this relation is one-to-one.
- `RigidSphere.differentialCrossSection_eq_radius_sq_div_four` :
  the differential cross section is `R² / 4`.
- `RigidSphere.totalCrossSection_eq_pi_mul_radius_sq` : the total cross section is `π R²`.

## iii. Table of contents

- A. The rigid sphere
- B. The collision
- C. The impact parameter and the scattering angle
- D. The cross sections

## iv. References

* Landau and Lifshitz, Mechanics, page 50, Section 18, Problem 1. [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics

open Real InnerProductGeometry
open scoped RealInnerProductSpace

/-!

## A. The rigid sphere

-/

/-- A fixed, smooth and perfectly rigid sphere, off which particles scatter elastically. -/
structure RigidSphere where
  /-- The radius of the sphere. -/
  radius : ℝ
  radius_pos : 0 < radius

namespace RigidSphere

/-!

## B. The collision

-/

/-- The velocity after a collision at a point of the sphere with outward normal `n`, for a particle
arriving with velocity `v`: the reflection of `v` in the plane tangent to the sphere. -/
noncomputable def reflectedVelocity (n v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ n)ᗮ.reflection v

/-- The collision reverses the component of the velocity along the outward unit normal. -/
lemma reflectedVelocity_eq_sub {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : reflectedVelocity n v = v - (2 * ⟪v, n⟫) • n := by
  rw [reflectedVelocity, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, hn, real_inner_comm]
  simp [two_smul, two_mul, add_smul]

/-- The collision is elastic: it preserves the speed of the particle. -/
lemma norm_reflectedVelocity (n v : EuclideanSpace ℝ (Fin 3)) : ‖reflectedVelocity n v‖ = ‖v‖ :=
  LinearIsometryEquiv.norm_map _ v

/-- The scattering angle: the angle between the velocities before and after a collision at a point
of the sphere with outward normal `n`, for a particle arriving with nonzero velocity `v`. -/
noncomputable def scatteringAngle (n v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  angle v (reflectedVelocity n v)

/-- The scattering angle is twice the angle between the incoming velocity and the outward normal,
minus `π`. The hypothesis `⟪v, n⟫ ≤ 0` says that the particle arrives from outside the sphere. -/
lemma scatteringAngle_eq_two_mul_angle_sub_pi {n v : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (hv : v ≠ 0) (hin : ⟪v, n⟫ ≤ 0) : scatteringAngle n v = 2 * angle v n - π := by
  have hle : π / 2 ≤ angle v n := inner_nonpos_iff_pi_div_two_le_angle.mp hin
  refine injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith, by linarith [angle_le_pi v n]⟩ ?_
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  change cos (angle v (reflectedVelocity n v)) = _
  rw [cos_angle, norm_reflectedVelocity, reflectedVelocity_eq_sub hn, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, cos_sub_pi, cos_two_mul, cos_angle, hn]
  field_simp
  ring

/-!

## C. The impact parameter and the scattering angle

-/

variable (S : RigidSphere)

/-- The impact parameter of a particle which strikes the sphere at the point with outward unit
normal `n` while moving with nonzero velocity `v`: the distance from the centre of the sphere to the
line along which the particle arrives. -/
noncomputable def impactParameter (n v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖S.radius • n - (⟪S.radius • n, v⟫ / ‖v‖ ^ 2) • v‖

/-- The impact parameter in terms of the angle between the incoming velocity and the outward
normal. -/
lemma impactParameter_eq_radius_mul_sin {n v : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (hv : v ≠ 0) : S.impactParameter n v = S.radius * sin (angle v n) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [impactParameter,
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg S.radius_pos.le (sin_angle_nonneg _ _)),
    norm_sub_sq_real, mul_pow, sin_sq, cos_angle, inner_smul_right, norm_smul,
    norm_smul, real_inner_smul_left, real_inner_comm, hn, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp
  ring

/-- The impact parameter of a particle scattered through the angle `χ`, for `χ` between
`0` and `π`. -/
noncomputable def impactParameterOfAngle (χ : ℝ) : ℝ := S.radius * cos (χ / 2)

/-- The law of reflection determines the impact parameter from the scattering angle. -/
lemma impactParameter_eq_impactParameterOfAngle {n v : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (hv : v ≠ 0) (hin : ⟪v, n⟫ ≤ 0) :
    S.impactParameter n v = S.impactParameterOfAngle (scatteringAngle n v) := by
  rw [S.impactParameter_eq_radius_mul_sin hn hv, impactParameterOfAngle,
    scatteringAngle_eq_two_mul_angle_sub_pi hn hv hin,
    show (2 * angle v n - π) / 2 = angle v n - π / 2 by ring, cos_sub_pi_div_two]

/-- The larger the scattering angle, the smaller the impact parameter. -/
lemma strictAntiOn_impactParameterOfAngle :
    StrictAntiOn S.impactParameterOfAngle (Set.Icc 0 π) := by
  intro χ₁ h₁ χ₂ h₂ h
  exact mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi (by linarith [h₁.1])
    (by linarith [h₂.2, pi_pos]) (by linarith)) S.radius_pos

/-- Each impact parameter between `0` and the radius of the sphere corresponds to exactly one
scattering angle between `0` and `π`. -/
lemma bijOn_impactParameterOfAngle :
    Set.BijOn S.impactParameterOfAngle (Set.Icc 0 π) (Set.Icc 0 S.radius) := by
  have hR := S.radius_pos
  refine ⟨fun χ hχ => ⟨mul_nonneg hR.le (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩),
    mul_le_of_le_one_right hR.le (cos_le_one _)⟩, S.strictAntiOn_impactParameterOfAngle.injOn,
    fun b hb => ⟨2 * arccos (b / S.radius), ⟨?_, ?_⟩, ?_⟩⟩
  · linarith [hχ.1, pi_pos]
  · linarith [hχ.2]
  · linarith [arccos_nonneg (b / S.radius)]
  · linarith [arccos_le_pi_div_two.mpr (div_nonneg hb.1 hR.le)]
  · rw [impactParameterOfAngle, mul_div_cancel_left₀ _ two_ne_zero,
      cos_arccos (by linarith [div_nonneg hb.1 hR.le]) ((div_le_one hR).mpr hb.2),
      mul_div_cancel₀ _ hR.ne']

/-- The rate of change of the impact parameter with the scattering angle. -/
lemma hasDerivAt_impactParameterOfAngle (χ : ℝ) :
    HasDerivAt S.impactParameterOfAngle (-(S.radius * sin (χ / 2) / 2)) χ := by
  have h := (((hasDerivAt_id χ).div_const 2).cos).const_mul S.radius
  exact h.congr_deriv (by simp; ring)

/-!

## D. The cross sections

Particles with impact parameters between `b` and `b + db` cross an area `2π b db` of the incoming
beam, and leave through the solid angle `2π sin χ dχ`. Since each scattering angle comes from a
single impact parameter, the ratio of the two is the differential cross section. We take this
standard formula as the definition.

-/

/-- The differential cross section per unit solid angle at the scattering angle `χ`,
`(b / sin χ) |db / dχ|` where `b` is the impact parameter as a function of `χ`.
It is meaningful for `χ` strictly between `0` and `π`; at the endpoints `sin χ = 0` and the
formula takes the junk value `0`. -/
noncomputable def differentialCrossSection (χ : ℝ) : ℝ :=
  S.impactParameterOfAngle χ / sin χ * |deriv S.impactParameterOfAngle χ|

/-- The scattering is isotropic: the differential cross section takes the same value
`R² / 4` at every angle strictly between `0` and `π`. -/
lemma differentialCrossSection_eq_radius_sq_div_four {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 π) :
    S.differentialCrossSection χ = S.radius ^ 2 / 4 := by
  have hs : 0 < sin (χ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hχ.1]) (by linarith [hχ.2, pi_pos])
  have hc : 0 < cos (χ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hχ.1, pi_pos], by linarith [hχ.2]⟩
  have hR := S.radius_pos
  rw [differentialCrossSection, (S.hasDerivAt_impactParameterOfAngle χ).deriv, abs_neg,
    abs_of_pos (by positivity), impactParameterOfAngle,
    show sin χ = 2 * sin (χ / 2) * cos (χ / 2) by rw [← sin_two_mul]; ring_nf]
  field_simp
  ring

/-- The total cross section: the differential cross section integrated over all directions. -/
noncomputable def totalCrossSection : ℝ :=
  ∫ χ in (0 : ℝ)..π, S.differentialCrossSection χ * (2 * π * sin χ)

/-- The total cross section is the area of the disc which the sphere presents to the particles. -/
lemma totalCrossSection_eq_pi_mul_radius_sq : S.totalCrossSection = π * S.radius ^ 2 := by
  have h : S.totalCrossSection = ∫ χ in (0 : ℝ)..π, S.radius ^ 2 / 4 * (2 * π) * sin χ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume π] with χ hπ hχ
    rw [Set.uIoc_of_le pi_pos.le] at hχ
    rw [S.differentialCrossSection_eq_radius_sq_div_four ⟨hχ.1, lt_of_le_of_ne hχ.2 hπ⟩]
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

end RigidSphere

end ClassicalMechanics
