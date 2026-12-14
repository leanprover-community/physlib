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

## ii. Key results

- `Electromagnetism.CircularCoil.magneticFieldOnAxis_eq` gives the magnetic field at any
  height on the axis of the loop.
- `Electromagnetism.CircularCoil.axialFarField_error_le_one_percent` bounds the error of the
  inverse-cube approximation by one percent of the exact field magnitude at heights ≥ 12.26 radii.
- `Electromagnetism.CircularCoil.tendsto_cube_mul_magneticFieldOnAxis` gives the coefficient
  of the inverse-cube decay along the positive z-axis.

## iii. Table of contents

- A. The circular current loop
- B. The magnetic field on the axis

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

/-- The leading inverse-cube approximation to the signed axial field at nonzero height. -/
def axialFarField (C : CircularCoil) (𝓕 : FreeSpace) (z : ℝ) : ℝ :=
  (𝓕.μ₀ * C.current * C.radius ^ 2 / 2) / |z| ^ 3

/-- At positive heights the absolute error factors into a geometric correction and the
exact field magnitude. This form also covers zero current. -/
lemma axialFarField_error_eq (C : CircularCoil) (𝓕 : FreeSpace) {z : ℝ} (hz : 0 < z) :
    |C.axialFarField 𝓕 z - C.magneticFieldOnAxis 𝓕 z 2| =
      (√(1 + (C.radius / z) ^ 2) ^ 3 - 1) * |C.magneticFieldOnAxis 𝓕 z 2| := by
  have hs : 1 ≤ √(1 + (C.radius / z) ^ 2) := by simp [sq_nonneg]
  have h := (eq_div_iff (by positivity)).mp (C.cube_mul_magneticFieldOnAxis_eq 𝓕 hz)
  have hfield : C.axialFarField 𝓕 z =
      √(1 + (C.radius / z) ^ 2) ^ 3 * C.magneticFieldOnAxis 𝓕 z 2 := by
    rw [axialFarField, abs_of_pos hz, div_eq_iff (pow_ne_zero 3 hz.ne'), ← h]
    ring
  rw [hfield, ← sub_one_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hs))]

/-- At heights of at least 12.26 radii the axial far-field approximation is within
one percent of the exact field magnitude, for either current direction. -/
lemma axialFarField_error_le_one_percent (C : CircularCoil) (𝓕 : FreeSpace) {z : ℝ}
    (hz : 12.26 * C.radius ≤ z) :
    |C.axialFarField 𝓕 z - C.magneticFieldOnAxis 𝓕 z 2| ≤
      |C.magneticFieldOnAxis 𝓕 z 2| / 100 := by
  have hr := C.radius_pos
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hratio : C.radius / z ≤ 50 / 613 := by
    rw [div_le_iff₀ hz']
    linarith
  have hden : √(1 + (C.radius / z) ^ 2) ^ 3 ≤ 101 / 100 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (1 + (50 / 613 : ℝ) ^ 2) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  rw [C.axialFarField_error_eq 𝓕 hz', div_eq_inv_mul _ (100 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hden]) (abs_nonneg _)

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

TODO "Prove that the magnetic field around a circular current loop is as given
  in the reference https://ntrs.nasa.gov/api/citations/20140002333/downloads/20140002333.pdf
  [ref: nasa_ntrs_20140002333]."

end CircularCoil
end Electromagnetism
