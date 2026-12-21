/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.Electromagnetism.Kinematics.MagneticField
/-!
# The magnetic field of a circular coil

We obtain the axial magnetic field of a circular current loop from its vector potential.

## i. Overview

The vector potential is a line integral of the current elements weighted by their inverse
distance to the field point. Taking its curl on the axis gives the Biot–Savart integral.

A circular wire in the xy-plane carries a steady current. At a point on the z-axis,
every current element is the same distance from the point. The transverse components
of the field cancel over one revolution, leaving a field along the axis.

## ii. Key results

- `Electromagnetism.CircularCoil.electromagneticPotential` is the static potential of the loop.
- `Electromagnetism.CircularCoil.magneticFieldOnAxis_eq` gives the magnetic field at any
  height on the axis of the loop.

## iii. Table of contents

- A. The circular current loop
  - A.1. The vector potential
- B. The magnetic field on the axis

## iv. References

* S. J. Ling, W. Moebs and J. Sanny, University Physics Volume 2,
  [section 12.4](https://openstax.org/books/university-physics-volume-2/pages/12-4-magnetic-field-of-a-current-loop),
  equation (12.15) for the axial field. [ref: ling_moebs_sanny_2016]
* https://ntrs.nasa.gov/api/citations/20140002333/downloads/20140002333.pdf.
  [ref: nasa_ntrs_20140002333]
-/

@[expose] public noncomputable section

namespace Electromagnetism

open Real MeasureTheory Matrix Set
open scoped Topology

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

private lemma contDiff_position (C : CircularCoil) {n : WithTop ℕ∞} : ContDiff ℝ n C.position := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [position] <;> fun_prop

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

/-- The point of the wire at angle `θ`. -/
def wirePoint (C : CircularCoil) (θ : ℝ) : Space 3 := Space.basis.repr.symm (C.position θ)

private lemma contDiff_wirePoint (C : CircularCoil) {n : WithTop ℕ∞} :
    ContDiff ℝ n C.wirePoint := Space.basis.repr.symm.contDiff.comp C.contDiff_position

/-!

### A.1. The vector potential

-/

/-- A current element's contribution to the vector potential, before the factor `μ₀ I / (4π)`. -/
def vectorPotentialIntegrand (C : CircularCoil) (x : Space 3) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := ‖x - C.wirePoint θ‖⁻¹ • deriv C.position θ

/-- The magnetostatic vector potential of the loop, evaluated away from the wire. -/
def vectorPotential (C : CircularCoil) (𝓕 : FreeSpace) (x : Space 3) :
    EuclideanSpace ℝ (Fin 3) :=
  (𝓕.μ₀ * C.current / (4 * π)) • ∫ θ in (0 : ℝ)..2 * π, C.vectorPotentialIntegrand x θ

/-- The electromagnetic potential of the steady current loop with zero scalar potential. -/
def electromagneticPotential (C : CircularCoil) (𝓕 : FreeSpace) : ElectromagneticPotential :=
  ElectromagneticPotential.ofStaticVectorPotential 𝓕.c (C.vectorPotential 𝓕)

/-- The spatial derivative of the vector-potential integrand away from the wire. -/
private def vectorPotentialIntegrandDeriv (C : CircularCoil) (x : Space 3) (θ : ℝ) :
    Space 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((-(‖x - C.wirePoint θ‖ ^ 3)⁻¹) • innerSL ℝ (x - C.wirePoint θ)).smulRight
    (deriv C.position θ)

private lemma hasFDerivAt_vectorPotentialIntegrand (C : CircularCoil) (x : Space 3) (θ : ℝ)
    (hx : x ≠ C.wirePoint θ) :
    HasFDerivAt (C.vectorPotentialIntegrand · θ) (C.vectorPotentialIntegrandDeriv x θ) x := by
  have hnorm : ‖x - C.wirePoint θ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hsquare := ((hasFDerivAt_id x).sub_const (C.wirePoint θ)).norm_sq
  have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt x hsquare
  simp only [Function.comp_def, id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id]
    at h
  have hinv := (hasDerivAt_inv hnorm).comp_hasFDerivAt x h
  refine (hinv.smul_const (deriv C.position θ)).congr_fderiv ?_
  ext v i
  simp [vectorPotentialIntegrandDeriv, smul_eq_mul, two_smul]
  field_simp [hnorm]
  ring

private lemma hasFDerivAt_vectorPotential (C : CircularCoil) (𝓕 : FreeSpace) (x : Space 3)
    (hx : x ∉ C.wirePoint '' uIcc (0 : ℝ) (2 * π)) :
    HasFDerivAt (C.vectorPotential 𝓕) ((𝓕.μ₀ * C.current / (4 * π)) •
      ∫ θ in (0 : ℝ)..2 * π, C.vectorPotentialIntegrandDeriv x θ) x := by
  let u := (C.wirePoint '' uIcc (0 : ℝ) (2 * π))ᶜ
  have hu : IsOpen u :=
    (isCompact_uIcc.image (C.contDiff_wirePoint (n := 1)).continuous).isClosed.isOpen_compl
  have hne (p : Space 3 × ℝ) (hp : p ∈ u ×ˢ uIcc (0 : ℝ) (2 * π)) :
      p.1 - C.wirePoint p.2 ≠ 0 :=
    sub_ne_zero.mpr fun h => hp.1 ⟨p.2, hp.2, h.symm⟩
  have hdisp : ContDiff ℝ 1 (fun p : Space 3 × ℝ => p.1 - C.wirePoint p.2) :=
    contDiff_fst.sub (C.contDiff_wirePoint.comp contDiff_snd)
  have htangent : ContDiff ℝ 1 (deriv C.position) := C.contDiff_position.deriv'
  have hf : ContDiffOn ℝ 1 (Function.uncurry C.vectorPotentialIntegrand)
      (u ×ˢ uIcc (0 : ℝ) (2 * π)) :=
    ((hdisp.contDiffOn.norm ℝ hne).inv fun p hp => norm_ne_zero_iff.mpr (hne p hp)).smul
      (htangent.comp contDiff_snd).contDiffOn
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hu.mem_nhds hx) hf
  have hderiv : (∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (C.vectorPotentialIntegrand · θ) x) =
      ∫ θ in (0 : ℝ)..2 * π, C.vectorPotentialIntegrandDeriv x θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    exact (C.hasFDerivAt_vectorPotentialIntegrand x θ (fun h => hx ⟨θ, hθ, h.symm⟩)).fderiv
  rw [hderiv] at hd
  exact hd.const_smul (𝓕.μ₀ * C.current / (4 * π))

/-!

## B. The magnetic field on the axis

-/

/-- The point at height `z` on the axis of the loop. -/
def axisPoint (z : ℝ) : Space 3 := Space.basis.repr.symm (EuclideanSpace.single 2 z)

/-- The Biot–Savart integrand at height `z`, before multiplying by `μ₀ I / (4π)`. -/
def axisIntegrand (C : CircularCoil) (z θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let displacement := EuclideanSpace.single 2 z - C.position θ
  (‖displacement‖ ^ 3)⁻¹ • (deriv C.position θ ⨯ₑ₃ displacement)

/-- The magnetic field of the loop at height `z` on its axis. -/
def magneticFieldOnAxis (C : CircularCoil) (𝓕 : FreeSpace) (z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (C.electromagneticPotential 𝓕).magneticField 𝓕.c 0 (axisPoint z)

/-- The magnetic field obtained from the loop's potential has the same axial value at every time. -/
lemma electromagneticPotential_magneticField_onAxis (C : CircularCoil) (𝓕 : FreeSpace)
    (t : Time) (z : ℝ) :
    (C.electromagneticPotential 𝓕).magneticField 𝓕.c t (axisPoint z) =
      C.magneticFieldOnAxis 𝓕 z := by
  simp only [magneticFieldOnAxis, electromagneticPotential,
    ElectromagneticPotential.ofStaticVectorPotential_magneticField]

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

private lemma repr_axis_sub_wirePoint (C : CircularCoil) (z θ : ℝ) :
    Space.basis.repr (axisPoint z - C.wirePoint θ) =
      EuclideanSpace.single 2 z - C.position θ := by
  simp [axisPoint, wirePoint]

private lemma norm_axis_sub_wirePoint (C : CircularCoil) (z θ : ℝ) :
    ‖axisPoint z - C.wirePoint θ‖ = √(C.radius ^ 2 + z ^ 2) := by
  rw [← Space.basis.repr.norm_map (axisPoint z - C.wirePoint θ), repr_axis_sub_wirePoint,
    norm_axis_sub_position]

private lemma axisPoint_not_mem_wire (C : CircularCoil) (z : ℝ) :
    axisPoint z ∉ C.wirePoint '' uIcc (0 : ℝ) (2 * π) := by
  rintro ⟨θ, _, hθ⟩
  have hdist : 0 < ‖axisPoint z - C.wirePoint θ‖ := by
    rw [norm_axis_sub_wirePoint]
    have := C.radius_pos
    positivity
  simp [hθ] at hdist

private lemma continuous_vectorPotentialIntegrandDeriv_onAxis (C : CircularCoil) (z : ℝ) :
    Continuous (fun θ => C.vectorPotentialIntegrandDeriv (axisPoint z) θ) := by
  have htangent : ContDiff ℝ 1 (deriv C.position) := C.contDiff_position.deriv'
  have hdisp : Continuous (fun θ => axisPoint z - C.wirePoint θ) :=
    continuous_const.sub (C.contDiff_wirePoint (n := 1)).continuous
  let projection (θ : ℝ) : Space 3 →L[ℝ] ℝ :=
    (-(√(C.radius ^ 2 + z ^ 2) ^ 3)⁻¹) • innerSL ℝ (axisPoint z - C.wirePoint θ)
  have hprojection : Continuous projection :=
    (continuous_const (y := -(√(C.radius ^ 2 + z ^ 2) ^ 3)⁻¹)).smul
      ((innerSL ℝ (E := Space 3)).continuous.comp hdisp)
  let rankOne : (Space 3 →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      Space 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.smulRightL ..
  have h : Continuous (fun θ => rankOne (projection θ) (deriv C.position θ)) :=
    (rankOne.continuous.comp hprojection).clm_apply htangent.continuous
  have heq (θ : ℝ) : C.vectorPotentialIntegrandDeriv (axisPoint z) θ =
      rankOne (projection θ) (deriv C.position θ) := by
    simp only [vectorPotentialIntegrandDeriv, norm_axis_sub_wirePoint, rankOne, projection,
      ContinuousLinearMap.smulRightL_apply_apply]
  simpa only [heq] using h

private lemma curlOfFDeriv_vectorPotentialIntegrandDeriv_onAxis (C : CircularCoil) (z θ : ℝ) :
    Space.curlOfFDeriv (C.vectorPotentialIntegrandDeriv (axisPoint z) θ) = C.axisIntegrand z θ := by
  have hcoord (i : Fin 3) : (axisPoint z - C.wirePoint θ) i =
      (EuclideanSpace.single 2 z - C.position θ : EuclideanSpace ℝ (Fin 3)) i := by
    rw [← Space.basis_repr_apply, repr_axis_sub_wirePoint]
  have hentry (j k : Fin 3) :
      C.vectorPotentialIntegrandDeriv (axisPoint z) θ (Space.basis j) k =
        -(√(C.radius ^ 2 + z ^ 2) ^ 3)⁻¹ *
          (EuclideanSpace.single 2 z - C.position θ : EuclideanSpace ℝ (Fin 3)) j *
          deriv C.position θ k := by
    calc
      _ = -(‖axisPoint z - C.wirePoint θ‖ ^ 3)⁻¹ *
          inner ℝ (axisPoint z - C.wirePoint θ) (Space.basis j) * deriv C.position θ k := rfl
      _ = _ := by rw [norm_axis_sub_wirePoint, Space.inner_basis, hcoord]
  refine PiLp.ext fun i => ?_
  simp only [axisIntegrand, norm_axis_sub_position, Space.curlOfFDeriv_apply, hentry]
  rw [axis_sub_position]
  fin_cases i <;> simp [crossProduct] <;> ring

/-- On the axis, taking the curl of the vector potential gives the Biot–Savart integral. -/
lemma magneticFieldOnAxis_eq_integral (C : CircularCoil) (𝓕 : FreeSpace) (z : ℝ) :
    C.magneticFieldOnAxis 𝓕 z =
      (𝓕.μ₀ * C.current / (4 * π)) • ∫ θ in (0 : ℝ)..2 * π, C.axisIntegrand z θ := by
  have h := C.hasFDerivAt_vectorPotential 𝓕 (axisPoint z) (C.axisPoint_not_mem_wire z)
  have hint := (C.continuous_vectorPotentialIntegrandDeriv_onAxis z).intervalIntegrable
    (μ := volume) 0 (2 * π)
  simp only [magneticFieldOnAxis, electromagneticPotential,
    ElectromagneticPotential.ofStaticVectorPotential_magneticField]
  rw [Space.curl_eq_curlOfFDeriv h.differentiableAt, h.fderiv, map_smul,
    ← Space.curlOfFDeriv.intervalIntegral_comp_comm hint]
  simp_rw [curlOfFDeriv_vectorPotentialIntegrandDeriv_onAxis]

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
  rw [magneticFieldOnAxis_eq_integral]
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

TODO "Prove that the magnetic field around a circular current loop is as given
  in the reference https://ntrs.nasa.gov/api/citations/20140002333/downloads/20140002333.pdf
  [ref: nasa_ntrs_20140002333]."

end CircularCoil
end Electromagnetism
