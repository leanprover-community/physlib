/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.SpaceAndTime.Space.CrossProduct
/-!
# The magnetic field of a circular coil

We evaluate the Biot–Savart integral on the axis of a circular current loop.

## i. Overview

A circular wire in the xy-plane carries a steady current. At a point on the z-axis,
every current element is the same distance from the point. The transverse components
of the field cancel over one revolution, leaving a field along the axis.
The magnetic dipole moment is the current times the oriented area of the loop.
It determines the leading term of the field far along the axis.

## ii. Key results

- `Electromagnetism.CircularCoil.magneticFieldOnAxis_eq` gives the magnetic field at any
  height on the axis of the loop.
- `Electromagnetism.CircularCoil.tendsto_cube_mul_magneticFieldOnAxis` gives the coefficient
  of the inverse-cube decay along the positive z-axis.
- `Electromagnetism.CircularCoil.magneticDipoleMoment_eq` evaluates the dipole moment
  of the loop as a vector with signed z-component `I π R²`.
- `Electromagnetism.CircularCoil.tendsto_cube_smul_magneticFieldOnAxis` expresses the
  far-field limit in terms of this moment.

## iii. Table of contents

- A. The circular current loop
- B. The magnetic field on the axis
- C. The magnetic dipole moment

## iv. References

* https://ntrs.nasa.gov/api/citations/20140002333/downloads/20140002333.pdf.
  [ref: nasa_ntrs_20140002333]
-/

@[expose] public noncomputable section

namespace Electromagnetism

open Real MeasureTheory Matrix

/-!

## A. The circular current loop

-/

/-- A circular current loop centered at the origin in the xy-plane. -/
structure CircularCoil where
  /-- Radius of the wire's circular path. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The signed current, positive for counterclockwise flow as viewed from the positive z-axis. -/
  current : ℝ

namespace CircularCoil

/-- Position on the loop at angle `θ` from the positive x-axis, measured in radians. -/
def position (C : CircularCoil) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![C.radius * cos θ, C.radius * sin θ, 0]

private lemma deriv_position (C : CircularCoil) (θ : ℝ) :
    deriv C.position θ = WithLp.toLp 2 ![-C.radius * sin θ, C.radius * cos θ, 0] := by
  have h : HasDerivAt (fun t : ℝ => ![C.radius * cos t, C.radius * sin t, 0])
      ![-C.radius * sin θ, C.radius * cos θ, 0] θ := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [mul_neg, neg_mul] using (hasDerivAt_cos θ).const_mul C.radius
    · simpa using (hasDerivAt_sin θ).const_mul C.radius
    · simpa using hasDerivAt_const θ (0 : ℝ)
  let toEuclidean := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  exact (toEuclidean.hasFDerivAt.comp_hasDerivAt θ h).deriv

/-!

## B. The magnetic field on the axis

-/

/-- The Biot–Savart integrand at height `z`, before multiplying by `μ₀ I / (4π)`. -/
def axisIntegrand (C : CircularCoil) (z θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let displacement := EuclideanSpace.single 2 z - C.position θ
  (‖displacement‖ ^ 3)⁻¹ • (deriv C.position θ ⨯ₑ₃ displacement)

/-- The magnetic field at height `z` on the axis of the loop, given by the Biot–Savart law. -/
def magneticFieldOnAxis (C : CircularCoil) (𝓕 : FreeSpace) (z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (𝓕.μ₀ * C.current / (4 * π)) • ∫ θ in (0 : ℝ)..2 * π, C.axisIntegrand z θ

private lemma axis_sub_position (C : CircularCoil) (z θ : ℝ) :
    EuclideanSpace.single 2 z - C.position θ =
      WithLp.toLp 2 ![-(C.radius * cos θ), -(C.radius * sin θ), z] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [position]

private lemma norm_axis_sub_position (C : CircularCoil) (z θ : ℝ) :
    ‖EuclideanSpace.single 2 z - C.position θ‖ = √(C.radius ^ 2 + z ^ 2) := by
  rw [axis_sub_position, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, sq_abs]
  nlinarith only [congrArg (C.radius ^ 2 * ·) (sin_sq_add_cos_sq θ)]

private lemma axisIntegrand_eq (C : CircularCoil) (z θ : ℝ) :
    C.axisIntegrand z θ = (√(C.radius ^ 2 + z ^ 2) ^ 3)⁻¹ •
      WithLp.toLp 2 ![C.radius * z * cos θ, C.radius * z * sin θ, C.radius ^ 2] := by
  simp only [axisIntegrand]
  rw [norm_axis_sub_position, deriv_position, axis_sub_position]
  congr 1
  ext i
  fin_cases i
  · simp [crossProduct]
    ring
  · simp [crossProduct]
    ring
  · simp [crossProduct]
    nlinarith only [congrArg (C.radius ^ 2 * ·) (sin_sq_add_cos_sq θ)]

/-- The field on the axis points along the z-axis, with signed component
`μ₀ I R² / (2 (R² + z²)^(3/2))`. -/
lemma magneticFieldOnAxis_eq (C : CircularCoil) (𝓕 : FreeSpace) (z : ℝ) :
    C.magneticFieldOnAxis 𝓕 z = EuclideanSpace.single 2
      (𝓕.μ₀ * C.current * C.radius ^ 2 / (2 * √(C.radius ^ 2 + z ^ 2) ^ 3)) := by
  rw [magneticFieldOnAxis]
  simp_rw [axisIntegrand_eq]
  rw [intervalIntegral.integral_smul]
  have hcont : Continuous (fun θ : ℝ =>
      WithLp.toLp 2 ![C.radius * z * cos θ, C.radius * z * sin θ, C.radius ^ 2]) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine PiLp.ext fun i => ?_
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 (2 * π))
  simp only [EuclideanSpace.coe_proj] at hi
  simp only [PiLp.smul_apply]
  rw [← hi]
  fin_cases i
  · simp [intervalIntegral.integral_const_mul, integral_cos]
  · simp [intervalIntegral.integral_const_mul, integral_sin]
  · simp [intervalIntegral.integral_const]
    have hdist : 0 < √(C.radius ^ 2 + z ^ 2) := by
      have := C.radius_pos
      positivity
    field_simp [pi_ne_zero, hdist.ne']
    ring

/-- At positive heights, scaling the axial field by `z³` isolates the dependence on the
ratio of the loop radius to the height. -/
lemma cube_mul_magneticFieldOnAxis_eq (C : CircularCoil) (𝓕 : FreeSpace) {z : ℝ} (hz : 0 < z) :
    z ^ 3 * C.magneticFieldOnAxis 𝓕 z 2 =
      (𝓕.μ₀ * C.current * C.radius ^ 2 / 2) / √(1 + (C.radius / z) ^ 2) ^ 3 := by
  have h : 1 + (C.radius / z) ^ 2 = (C.radius ^ 2 + z ^ 2) / z ^ 2 := by
    rw [div_pow, add_div, div_self (pow_ne_zero 2 hz.ne'), add_comm]
  rw [magneticFieldOnAxis_eq, PiLp.single_eq_same, h, Real.sqrt_div' _ (sq_nonneg z),
    Real.sqrt_sq hz.le, div_pow, div_div_eq_mul_div]
  ring

open Filter Topology in
/-- Far along the positive z-axis, the axial field multiplied by `z³` tends to `μ₀ I R² / 2`. -/
lemma tendsto_cube_mul_magneticFieldOnAxis (C : CircularCoil) (𝓕 : FreeSpace) :
    Tendsto (fun z : ℝ => z ^ 3 * C.magneticFieldOnAxis 𝓕 z 2) atTop
      (𝓝 (𝓕.μ₀ * C.current * C.radius ^ 2 / 2)) := by
  have hratio : Tendsto (fun z : ℝ => C.radius / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun z : ℝ => √(1 + (C.radius / z) ^ 2) ^ 3) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hratio.pow 2)).sqrt.pow 3
  have h := (tendsto_const_nhds (x := 𝓕.μ₀ * C.current * C.radius ^ 2 / 2)).div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (C.cube_mul_magneticFieldOnAxis_eq 𝓕 hz).symm

/-!

## C. The magnetic dipole moment

-/

/-- The magnetic dipole moment of the loop. The integral of `r × dr` around the loop
gives twice its oriented area vector. -/
def magneticDipoleMoment (C : CircularCoil) : EuclideanSpace ℝ (Fin 3) :=
  (C.current / 2) • ∫ θ in (0 : ℝ)..2 * π, C.position θ ⨯ₑ₃ deriv C.position θ

private lemma position_cross_deriv_position (C : CircularCoil) (θ : ℝ) :
    C.position θ ⨯ₑ₃ deriv C.position θ = EuclideanSpace.single 2 (C.radius ^ 2) := by
  rw [deriv_position]
  ext i
  fin_cases i <;> simp [position, crossProduct]
  nlinarith only [congrArg (C.radius ^ 2 * ·) (sin_sq_add_cos_sq θ)]

/-- The dipole moment points along the positive z-axis for a counterclockwise current
as seen from that axis, and reverses with the current. -/
lemma magneticDipoleMoment_eq (C : CircularCoil) :
    C.magneticDipoleMoment = EuclideanSpace.single 2 (C.current * (π * C.radius ^ 2)) := by
  simp_rw [magneticDipoleMoment, position_cross_deriv_position, intervalIntegral.integral_const]
  ext i
  fin_cases i <;> simp
  ring

open Filter Topology in
/-- Far along the positive z-axis, the field scaled by `z³` tends to the magnetic dipole
moment multiplied by `μ₀ / (2π)`. -/
lemma tendsto_cube_smul_magneticFieldOnAxis (C : CircularCoil) (𝓕 : FreeSpace) :
    Tendsto (fun z : ℝ => z ^ 3 • C.magneticFieldOnAxis 𝓕 z) atTop
      (𝓝 ((𝓕.μ₀ / (2 * π)) • C.magneticDipoleMoment)) := by
  convert (C.tendsto_cube_mul_magneticFieldOnAxis 𝓕).smul_const
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) using 2
  · ext i
    fin_cases i <;> simp [magneticFieldOnAxis_eq]
  · ext i
    fin_cases i <;> simp [magneticDipoleMoment_eq]
    field_simp [pi_ne_zero]

TODO "Prove that the magnetic field around a circular current loop is as given
  in the reference https://ntrs.nasa.gov/api/citations/20140002333/downloads/20140002333.pdf
  [ref: nasa_ntrs_20140002333]."

end CircularCoil
end Electromagnetism
