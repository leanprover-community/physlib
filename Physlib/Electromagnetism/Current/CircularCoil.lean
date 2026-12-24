/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import Physlib.Electromagnetism.TemperedDistributional.Dynamics.IsExtrema
public import Physlib.SpaceAndTime.Space.Norm.Basic
/-!
# A circular current loop and its magnetic field

We derive the axial field and prove Maxwell's equations for a steady circular line current.

## i. Overview

The vector potential is a line integral of the current elements weighted by their inverse
distance to the field point. Taking its curl on the axis gives the Biot–Savart integral.

A circular wire in the xy-plane carries a steady current. At a point on the z-axis,
every current element is the same distance from the point. The transverse components
of the field cancel over one revolution, leaving a field along the axis.

On the wire the inverse distance is singular. We interpret the same vector potential as
a tempered distribution. Its Laplacian picks out the current on the wire, and its divergence
vanishes because the path is closed. This gives Maxwell's equations on all of space.

The magnetic dipole moment is half the integral of position crossed with current density.
It equals the current times the oriented area of the loop and determines the leading
term of the field far along the axis.

## ii. Key results

- `Electromagnetism.CircularCoil.wireCurrent_apply` gives the current as a line integral.
- `Electromagnetism.CircularCoil.vectorPotentialDist_apply` relates the distributional
  potential to the function used in the axial field calculation.
- `Electromagnetism.CircularCoil.electromagneticPotential_isExtrema` shows that the potential
  solves the field equations with the loop as its source.
- `Electromagnetism.CircularCoil.magneticFieldDist_div` and
  `Electromagnetism.CircularCoil.magneticFieldDist_faraday` give the two homogeneous equations.
- `Electromagnetism.CircularCoil.magneticFieldOnAxis_eq` gives the magnetic field at any
  height on the axis of the loop.
- `Electromagnetism.CircularCoil.tendsto_cube_mul_magneticFieldOnAxis` gives the coefficient
  of the inverse-cube decay along the positive z-axis.
- `Electromagnetism.CircularCoil.magneticDipoleMoment_eq_integral` reduces the moment of
  the current distribution to a line integral around the wire.
- `Electromagnetism.CircularCoil.magneticDipoleMoment_eq` evaluates the dipole moment
  of the loop as a vector with signed z-component `I π R²`.
- `Electromagnetism.CircularCoil.tendsto_cube_smul_magneticFieldOnAxis` expresses the
  far-field limit in terms of this moment.

## iii. Table of contents

- A. The circular current loop
  - A.1. The vector potential
  - A.2. The loop as a source and potential
  - A.3. Maxwell's equations
- B. The magnetic field on the axis
- C. The magnetic dipole moment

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

/-- The pointwise representative with zero scalar potential, used away from the wire. -/
def offWirePotential (C : CircularCoil) (𝓕 : FreeSpace) : ElectromagneticPotential :=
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

end CircularCoil
end Electromagnetism
end

public noncomputable section

namespace Electromagnetism.CircularCoil
open Real MeasureTheory Set

/-!

### A.2. The loop as a source and potential

We integrate a translated kernel against the tangent vector over one turn. A point mass at
zero gives the line current. The inverse distance with respect to volume gives the potential.
The bounds below justify both integrations against Schwartz test functions.

-/

open Physlib Distribution SchwartzMap
open Space hiding deriv
open SpaceTime

private lemma continuous_tangent (C : CircularCoil) :
    Continuous (deriv C.position) :=
  (C.contDiff_position (n := 1)).continuous_deriv le_rfl

/-- Angular measure for one traversal of the wire. -/
private abbrev turn : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))

/-- The test function at displacement `x` from a current element, weighted by the kernel. -/
private def pairing (C : CircularCoil) (k : Space 3 → ℝ) (η : 𝓢(Space 3, ℝ))
    (p : ℝ × Space 3) : EuclideanSpace ℝ (Fin 3) :=
  (η (p.2 + C.wirePoint p.1) * k p.2) • deriv C.position p.1

private lemma pairing_bound (C : CircularCoil) (r : ℕ) (k : Space 3 → ℝ)
    (η : 𝓢(Space 3, ℝ)) (p : ℝ × Space 3) :
    ‖C.pairing k η p‖ ≤
      ((1 + ‖C.wirePoint p.1‖) ^ r * ‖deriv C.position p.1‖ *
        (‖((1 + ‖p.2‖) ^ r)⁻¹‖ * ‖k p.2‖)) *
        (2 ^ r * (Finset.Iic (r, 0)).sup (schwartzSeminormFamily ℝ (Space 3) ℝ) η) := by
  have ht := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (r, 0))
    (k := r) (n := 0) le_rfl le_rfl η (p.2 + C.wirePoint p.1)
  rw [norm_iteratedFDeriv_zero] at ht
  have htri : 1 + ‖p.2‖ ≤ (1 + ‖C.wirePoint p.1‖) * (1 + ‖p.2 + C.wirePoint p.1‖) := by
    have hx := norm_sub_le (p.2 + C.wirePoint p.1) (C.wirePoint p.1)
    rw [add_sub_cancel_right] at hx
    nlinarith [mul_nonneg (norm_nonneg (C.wirePoint p.1)) (norm_nonneg (p.2 + C.wirePoint p.1))]
  have hb : ‖η (p.2 + C.wirePoint p.1)‖ ≤ (1 + ‖C.wirePoint p.1‖) ^ r *
      (2 ^ r * (Finset.Iic (r, 0)).sup (schwartzSeminormFamily ℝ (Space 3) ℝ) η) *
      ((1 + ‖p.2‖) ^ r)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), mul_comm]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htri r)
      (norm_nonneg _)).trans
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [pairing, norm_smul, norm_mul,
    Real.norm_of_nonneg (show 0 ≤ ((1 + ‖p.2‖) ^ r)⁻¹ by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg (k p.2)))
    (norm_nonneg (deriv C.position p.1))).trans (le_of_eq (by ring))

private lemma angular_weight_integrable (C : CircularCoil) (r : ℕ) :
    Integrable (fun θ => (1 + ‖C.wirePoint θ‖) ^ r * ‖deriv C.position θ‖) turn := by
  have hw := (C.contDiff_wirePoint (n := 1)).continuous
  have ht := C.continuous_tangent
  exact Continuous.integrableOn_Ioc (by fun_prop)

private lemma pairing_integrable (C : CircularCoil) {μ : Measure (Space 3)}
    {k : Space 3 → ℝ} (hk : Measurable k) {r : ℕ}
    (hr : Integrable (fun x => ‖((1 + ‖x‖) ^ r)⁻¹‖ * ‖k x‖) μ) (η : 𝓢(Space 3, ℝ)) :
    Integrable (C.pairing k η) (turn.prod μ) := by
  have hw := (C.contDiff_wirePoint (n := 1)).continuous
  have ht := C.continuous_tangent
  refine (((C.angular_weight_integrable r).mul_prod hr).mul_const _).mono' ?_
    (.of_forall (C.pairing_bound r k η))
  exact (((η.continuous.comp (continuous_snd.add (hw.comp continuous_fst))).measurable.mul
    (hk.comp measurable_snd)).smul (ht.comp continuous_fst).measurable).aestronglyMeasurable

/-- Integrate a translated scalar kernel along the oriented wire. -/
private def loopDist (C : CircularCoil) (μ : Measure (Space 3))
    (k : Space 3 → ℝ) (hk : Measurable k)
    (h : ∃ r : ℕ, Integrable (fun x => ‖((1 + ‖x‖) ^ r)⁻¹‖ * ‖k x‖) μ) :
    (Space 3) →d[ℝ] EuclideanSpace ℝ (Fin 3) := by
  refine mkCLMtoNormedSpace (fun η => ∫ p, C.pairing k η p ∂turn.prod μ) ?_ ?_ ?_
  · intro η ξ
    obtain ⟨r, hr⟩ := h
    rw [← integral_add (C.pairing_integrable hk hr η) (C.pairing_integrable hk hr ξ)]
    simp only [pairing, _root_.add_apply, add_mul, add_smul]
  · intro a η
    rw [← integral_smul]
    simp only [pairing, _root_.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, smul_smul]
  · obtain ⟨r, hr⟩ := h
    let g (p : ℝ × Space 3) := (1 + ‖C.wirePoint p.1‖) ^ r * ‖deriv C.position p.1‖ *
      (‖((1 + ‖p.2‖) ^ r)⁻¹‖ * ‖k p.2‖)
    have hg : Integrable g (turn.prod μ) := (C.angular_weight_integrable r).mul_prod hr
    refine ⟨Finset.Iic (r, 0), (∫ p, g p ∂turn.prod μ) * 2 ^ r, ?_, fun η => ?_⟩
    · dsimp [g]
      positivity
    · rw [mul_assoc, ← integral_mul_const]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono (C.pairing_integrable hk hr η).norm (hg.mul_const _) (C.pairing_bound r k η))

private lemma loopDist_apply (C : CircularCoil) (μ : Measure (Space 3))
    (k : Space 3 → ℝ) (hk : Measurable k) (h) (η : 𝓢(Space 3, ℝ)) :
    C.loopDist μ k hk h η = ∫ p, C.pairing k η p ∂turn.prod μ := rfl

private lemma kernel_decay :
    ∃ r : ℕ, Integrable (fun x : Space 3 => ‖((1 + ‖x‖) ^ r)⁻¹‖ * ‖‖x‖⁻¹‖) volume := by
  obtain ⟨r, hr⟩ := (IsDistBounded.inv (d := 3)).integrable_mul_inv_pow
  exact ⟨r, by simpa [norm_smul] using hr.norm⟩

/-- The steady spatial current concentrated on the circular wire. -/
def wireCurrent (C : CircularCoil) : (Space 3) →d[ℝ] EuclideanSpace ℝ (Fin 3) :=
  C.current • C.loopDist (Measure.dirac 0) (fun _ => 1) measurable_const
    ⟨0, integrable_dirac (by simp)⟩

/-- The current samples a test function only along the wire, in the tangent direction. -/
lemma wireCurrent_apply (C : CircularCoil) (η : 𝓢(Space 3, ℝ)) :
    C.wireCurrent η = C.current • ∫ θ in (0 : ℝ)..2 * π,
      η (C.wirePoint θ) • deriv C.position θ := by
  rw [intervalIntegral.integral_of_le (by positivity)]
  have hi := C.pairing_integrable (k := fun _ => (1 : ℝ)) measurable_const
    (μ := Measure.dirac 0) (r := 0) (integrable_dirac (by simp)) η
  simp only [wireCurrent, loopDist_apply, _root_.smul_apply]
  rw [integral_prod _ hi]
  simp [pairing, turn]

/-- A test function vanishing on the wire detects no current. -/
lemma wireCurrent_eq_zero_of_vanishes_on_wire (C : CircularCoil) (η : 𝓢(Space 3, ℝ))
    (h : ∀ θ ∈ Icc 0 (2 * π), η (C.wirePoint θ) = 0) : C.wireCurrent η = 0 := by
  rw [wireCurrent_apply, intervalIntegral.integral_of_le (by positivity)]
  refine (congrArg (C.current • ·) (integral_eq_zero_of_ae ?_)).trans (smul_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  simp [h θ (Ioc_subset_Icc_self hθ)]

/-- The spatial vector potential as a tempered distribution. -/
def vectorPotentialDist (C : CircularCoil) (𝓕 : FreeSpace) :
    (Space 3) →d[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (𝓕.μ₀ * C.current / (4 * π)) •
    C.loopDist volume (fun x => ‖x‖⁻¹) (by fun_prop) kernel_decay

/-- The static electromagnetic potential of the loop, including the singularity on the wire. -/
def electromagneticPotential (C : CircularCoil) (𝓕 : FreeSpace) :
    TempDistElectromagneticPotential :=
  TempDistElectromagneticPotential.ofStaticVectorPotential 𝓕.c (C.vectorPotentialDist 𝓕)

/-- The four-current of the neutral loop with a steady current. -/
def fourCurrent (C : CircularCoil) (c : SpeedOfLight) : TempDistLorentzCurrentDensity 3 :=
  (timeSliceOfTempDist c).symm (Lorentz.Vector.ofSpatialComponent ∘L constantTime C.wireCurrent)

private lemma kernel_integrable (C : CircularCoil) (η : 𝓢(Space 3, ℝ)) :
    Integrable (C.pairing (fun x => ‖x‖⁻¹) η) (turn.prod volume) := by
  obtain ⟨r, hr⟩ := kernel_decay
  exact C.pairing_integrable (by fun_prop) hr η

private lemma potential_integrable (C : CircularCoil) (η : 𝓢(Space 3, ℝ)) :
    Integrable (fun p : ℝ × Space 3 => η p.2 • C.vectorPotentialIntegrand p.2 p.1)
      (turn.prod volume) := by
  have hw := (C.contDiff_wirePoint (n := 1)).continuous
  have ht := C.continuous_tangent
  rw [integrable_prod_iff]
  · constructor
    · exact .of_forall fun θ =>
        ((IsDistBounded.inv_shift (C.wirePoint θ)).smul_const
          (deriv C.position θ)).integrable_space η
    · have h := (C.kernel_integrable η).norm.integral_prod_left
      refine h.congr (.of_forall fun θ => ?_)
      dsimp only
      rw [← integral_sub_right_eq_self (fun x =>
        ‖C.pairing (fun x => ‖x‖⁻¹) η (θ, x)‖) (C.wirePoint θ)]
      simp only [pairing, sub_add_cancel, vectorPotentialIntegrand, smul_smul]
  · simp only [vectorPotentialIntegrand]
    fun_prop

/-- The distribution is represented by the same potential used in the axial calculation. -/
lemma vectorPotentialDist_apply (C : CircularCoil) (𝓕 : FreeSpace) (η : 𝓢(Space 3, ℝ)) :
    C.vectorPotentialDist 𝓕 η = ∫ x, η x • C.vectorPotential 𝓕 x := by
  simp only [vectorPotentialDist, _root_.smul_apply, loopDist_apply, vectorPotential,
    intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
  simp_rw [smul_comm (η _) (𝓕.μ₀ * C.current / (4 * π)), ← integral_smul (η _)]
  rw [integral_smul]
  rw [integral_prod _ (C.kernel_integrable η)]
  congr 1
  rw [← integral_prod_symm _ (C.potential_integrable η), integral_prod _ (C.potential_integrable η)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  dsimp only
  rw [← integral_sub_right_eq_self (fun x => C.pairing (fun x => ‖x‖⁻¹) η (θ, x))
    (C.wirePoint θ)]
  simp only [pairing, sub_add_cancel, vectorPotentialIntegrand, smul_smul]

private lemma potential_eq_superposition (C : CircularCoil) (𝓕 : FreeSpace)
    (η : 𝓢(Space 3, ℝ)) :
    C.vectorPotentialDist 𝓕 η = (𝓕.μ₀ * C.current / (4 * π)) •
      ∫ θ, distOfFunction (fun x => ‖x - C.wirePoint θ‖⁻¹)
        (IsDistBounded.inv_shift (C.wirePoint θ)) η • deriv C.position θ ∂turn := by
  rw [vectorPotentialDist_apply]
  simp only [vectorPotential, intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
  simp_rw [smul_comm (η _) (𝓕.μ₀ * C.current / (4 * π)), ← integral_smul (η _)]
  rw [integral_smul]
  rw [← integral_prod_symm _ (C.potential_integrable η), integral_prod _ (C.potential_integrable η)]
  simp only [vectorPotentialIntegrand, smul_smul, distOfFunction_apply, smul_eq_mul,
    integral_smul_const]

/-- Each component of the vector potential solves the Poisson equation with the wire source. -/
lemma vectorPotentialDist_laplacian (C : CircularCoil) (𝓕 : FreeSpace) (η : 𝓢(Space 3, ℝ)) :
    C.vectorPotentialDist 𝓕 (Laplacian.laplacian η) = (-𝓕.μ₀) • C.wireCurrent η := by
  rw [potential_eq_superposition, wireCurrent_apply,
    intervalIntegral.integral_of_le (by positivity)]
  simp_rw [← distLaplacian_apply, distLaplacian_inv_norm_sub, _root_.smul_apply,
    diracDelta_apply, smul_assoc]
  rw [integral_smul, smul_smul, smul_smul]
  congr 1
  field_simp [pi_ne_zero]

private lemma tangent_derivative (C : CircularCoil) (η : 𝓢(Space 3, ℝ))
    (x : Space 3) (θ : ℝ) :
    HasDerivAt (fun t => η (x + C.wirePoint t))
      (∑ i, fderiv ℝ η (x + C.wirePoint θ) (basis i) * deriv C.position θ i) θ := by
  have hp := (C.contDiff_position (n := 1)).differentiable one_ne_zero θ
  have hw : HasDerivAt C.wirePoint (basis.repr.symm (deriv C.position θ)) θ :=
    basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      θ hp.hasDerivAt
  have h := (η.differentiableAt (x := x + C.wirePoint θ)).hasFDerivAt.comp_hasDerivAt θ
    (hw.const_add x)
  rw [fderiv_eq_sum_deriv] at h
  simpa only [← basis_repr_apply, LinearIsometryEquiv.apply_symm_apply,
    deriv_eq_fderiv_basis, smul_eq_mul, mul_comm, Function.comp_def] using h

private lemma tangent_integral_zero (C : CircularCoil) (η : 𝓢(Space 3, ℝ)) (x : Space 3) :
    (∫ θ, ∑ i, fderiv ℝ η (x + C.wirePoint θ) (basis i) * deriv C.position θ i ∂turn) = 0 := by
  have hw := (C.contDiff_wirePoint (n := 1)).continuous
  have ht := C.continuous_tangent
  have hf : Continuous (fderiv ℝ η) := (η.smooth 1).continuous_fderiv (by simp)
  rw [turn, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => C.tangent_derivative η x θ)]
  · simp [wirePoint, position]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma component_integrable (C : CircularCoil) (η : 𝓢(Space 3, ℝ)) (i : Fin 3) :
    Integrable (fun p => C.pairing (fun x => ‖x‖⁻¹) η p i) (turn.prod volume) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (C.kernel_integrable η)

private lemma component_eval (C : CircularCoil) (𝓕 : FreeSpace)
    (η : 𝓢(Space 3, ℝ)) (i : Fin 3) :
    C.vectorPotentialDist 𝓕 η i = (𝓕.μ₀ * C.current / (4 * π)) *
      ∫ p, C.pairing (fun x => ‖x‖⁻¹) η p i ∂turn.prod volume := by
  simp only [vectorPotentialDist, _root_.smul_apply, loopDist_apply, PiLp.smul_apply, smul_eq_mul]
  exact congrArg (_ * ·) ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (C.kernel_integrable η)).symm

/-- The closed loop gives a divergence-free vector potential (Coulomb gauge). -/
lemma vectorPotentialDist_div (C : CircularCoil) (𝓕 : FreeSpace) :
    distDiv (C.vectorPotentialDist 𝓕) = 0 := by
  ext η
  rw [distDiv_apply_eq_sum_distDeriv]
  simp only [distDeriv_apply, fderivD_apply, PiLp.neg_apply, component_eval,
    ← Finset.mul_sum, Finset.sum_neg_distrib, _root_.zero_apply]
  rw [← integral_finsetSum _ (fun i _ => C.component_integrable _ i)]
  rw [integral_prod_symm _ (integrable_finsetSum _ (fun i _ => C.component_integrable _ i))]
  simp only [pairing, PiLp.smul_apply, smul_eq_mul, evalCLM_apply_apply, fderivCLM_apply]
  simp_rw [mul_right_comm _ ‖_‖⁻¹, ← Finset.sum_mul, integral_mul_const,
    tangent_integral_zero, zero_mul, integral_zero, mul_zero, neg_zero]

/-!

### A.3. Maxwell's equations

We first prove the field equations in the form `TempDistElectromagneticPotential.IsExtrema`.
We then give all four laws in terms of the electric and magnetic fields.

-/

/-- A neutral loop has no charge density. -/
lemma fourCurrent_chargeDensity (C : CircularCoil) (c : SpeedOfLight) :
    (C.fourCurrent c).chargeDensity c = 0 := by
  ext η
  simp [fourCurrent, TempDistLorentzCurrentDensity.chargeDensity,
    Lorentz.Vector.ofSpatialComponent]

/-- The spatial part of the four-current is the steady line current. -/
lemma fourCurrent_currentDensity (C : CircularCoil) (c : SpeedOfLight) :
    (C.fourCurrent c).currentDensity c = constantTime C.wireCurrent := by
  ext η i
  simp [fourCurrent, TempDistLorentzCurrentDensity.currentDensity,
    Lorentz.Vector.ofSpatialComponent, EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- The spatial part of the potential is time independent. -/
lemma electromagneticPotential_vectorPotential (C : CircularCoil) (𝓕 : FreeSpace) :
    (C.electromagneticPotential 𝓕).vectorPotential 𝓕.c =
      constantTime (C.vectorPotentialDist 𝓕) := by
  ext η i
  simp [electromagneticPotential, TempDistElectromagneticPotential.ofStaticVectorPotential,
    TempDistElectromagneticPotential.ofVectorPotential,
    TempDistElectromagneticPotential.vectorPotential,
    Lorentz.Vector.ofSpatialComponent, EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- The stationary neutral loop has zero electric field. -/
lemma electromagneticPotential_electricField (C : CircularCoil) (𝓕 : FreeSpace) :
    (C.electromagneticPotential 𝓕).electricField 𝓕.c = 0 := by
  have hs : (C.electromagneticPotential 𝓕).scalarPotential 𝓕.c = 0 := by
    ext η
    simp [electromagneticPotential, TempDistElectromagneticPotential.ofStaticVectorPotential,
      TempDistElectromagneticPotential.ofVectorPotential,
      TempDistElectromagneticPotential.scalarPotential, Lorentz.Vector.ofSpatialComponent]
  simp [TempDistElectromagneticPotential.electricField, hs,
    electromagneticPotential_vectorPotential, constantTime_distTimeDeriv]

private lemma potential_second_derivatives (C : CircularCoil) (𝓕 : FreeSpace)
    (η : 𝓢(Space 3, ℝ)) (i : Fin 3) :
    (∑ j, distDeriv j (distDeriv j (C.vectorPotentialDist 𝓕)) η i) =
      -𝓕.μ₀ * C.wireCurrent η i := by
  have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
    (C.vectorPotentialDist_laplacian 𝓕 η)
  rw [SchwartzMap.laplacian_eq_sum basis η, map_sum] at h
  simp only [distDeriv_apply, fderivD_apply, neg_neg]
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.coe_proj] at h
  exact h

private lemma potential_mixed_derivatives (C : CircularCoil) (𝓕 : FreeSpace)
    (η : 𝓢(Space 3, ℝ)) (i : Fin 3) :
    (∑ j, distDeriv j (distDeriv i (C.vectorPotentialDist 𝓕)) η j) = 0 := by
  have h := congrArg (fun D : (Space 3) →d[ℝ] ℝ =>
    D (SchwartzMap.evalCLM ℝ (Space 3) ℝ (basis i) (fderivCLM ℝ (Space 3) ℝ η)))
    (C.vectorPotentialDist_div 𝓕)
  simp only [distDiv_apply_eq_sum_distDeriv, _root_.zero_apply] at h
  simp_rw [distDeriv_commute i, distDeriv_apply i, fderivD_apply, PiLp.neg_apply,
    Finset.sum_neg_distrib, h, neg_zero]

/-- The electromagnetic potential of a circular loop satisfies Maxwell's equations
with the steady line current as its source, including on the wire. -/
lemma electromagneticPotential_isExtrema (C : CircularCoil) (𝓕 : FreeSpace) :
    TempDistElectromagneticPotential.IsExtrema 𝓕 (C.electromagneticPotential 𝓕)
      (C.fourCurrent 𝓕.c) := by
  rw [TempDistElectromagneticPotential.isExtrema_iff_vectorPotential,
    electromagneticPotential_electricField, fourCurrent_chargeDensity,
    electromagneticPotential_vectorPotential, fourCurrent_currentDensity]
  simp only [map_zero, _root_.zero_apply, PiLp.zero_apply, mul_zero, implies_true, true_and,
    constantTime_distSpaceDeriv, constantTime_apply, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, potential_second_derivatives, potential_mixed_derivatives]
  intros
  ring

/-- The magnetic field of the loop. The minus sign converts the component order of
`Space.distSpaceCurl` to that of `Space.curl`, so that the first component is ∂₁ A₂ - ∂₂ A₁. -/
def magneticFieldDist (C : CircularCoil) (𝓕 : FreeSpace) :
    (Time × Space 3) →d[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -distSpaceCurl ((C.electromagneticPotential 𝓕).vectorPotential 𝓕.c)

/-- The field components are the cyclic entries of the magnetic field matrix. -/
lemma magneticFieldDist_apply (C : CircularCoil) (𝓕 : FreeSpace)
    (η : 𝓢(Time × Space 3, ℝ)) (i : Fin 3) :
    C.magneticFieldDist 𝓕 η i =
      ((PiLp.basisFun 2 ℝ (Fin 3)).tensorProduct (PiLp.basisFun 2 ℝ (Fin 3))).repr
        ((C.electromagneticPotential 𝓕).magneticFieldMatrix 𝓕.c η) (i + 2, i + 1) := by
  rw [TempDistElectromagneticPotential.magneticFieldMatrix_basis_repr_eq_vector_potential]
  fin_cases i <;> simp [magneticFieldDist, distSpaceCurl, neg_sub]

/-- Gauss's law for magnetism holds across the wire. -/
lemma magneticFieldDist_div (C : CircularCoil) (𝓕 : FreeSpace) :
    distSpaceDiv (C.magneticFieldDist 𝓕) = 0 := by
  rw [magneticFieldDist, electromagneticPotential_vectorPotential, constantTime_spaceCurlD,
    map_neg, constantTime_distSpaceDiv, distDiv_distCurl_eq_zero, map_zero, neg_zero]

/-- Faraday's law holds because the electric field vanishes and the magnetic field is static. -/
lemma magneticFieldDist_faraday (C : CircularCoil) (𝓕 : FreeSpace) :
    -distSpaceCurl ((C.electromagneticPotential 𝓕).electricField 𝓕.c) +
      distTimeDeriv (C.magneticFieldDist 𝓕) = 0 := by
  rw [electromagneticPotential_electricField, magneticFieldDist,
    electromagneticPotential_vectorPotential, constantTime_spaceCurlD, map_neg,
    constantTime_distTimeDeriv, map_zero, neg_zero, zero_add]

/-- Gauss's law for the electric field of the loop. -/
lemma electromagneticPotential_gauss (C : CircularCoil) (𝓕 : FreeSpace) :
    distSpaceDiv ((C.electromagneticPotential 𝓕).electricField 𝓕.c) =
      (1 / 𝓕.ε₀) • (C.fourCurrent 𝓕.c).chargeDensity 𝓕.c := by
  rw [electromagneticPotential_electricField, fourCurrent_chargeDensity, map_zero, smul_zero]

private lemma magneticFieldDist_curl (C : CircularCoil) (𝓕 : FreeSpace)
    (η : 𝓢(Time × Space 3, ℝ)) (i : Fin 3) :
    (-distSpaceCurl (C.magneticFieldDist 𝓕)) η i =
      ∑ j, -(distSpaceDeriv j (distSpaceDeriv j
        ((C.electromagneticPotential 𝓕).vectorPotential 𝓕.c)) η i -
        distSpaceDeriv j (distSpaceDeriv i
          ((C.electromagneticPotential 𝓕).vectorPotential 𝓕.c)) η j) := by
  fin_cases i <;> simp [magneticFieldDist, Fin.sum_univ_three, distSpaceCurl,
    distSpaceDeriv_apply'] <;> abel

/-- Ampère's law for the steady loop, whose electric field is identically zero. -/
lemma magneticFieldDist_ampere (C : CircularCoil) (𝓕 : FreeSpace) :
    -distSpaceCurl (C.magneticFieldDist 𝓕) = 𝓕.μ₀ • (C.fourCurrent 𝓕.c).currentDensity 𝓕.c := by
  ext η i
  have h := ((TempDistElectromagneticPotential.isExtrema_iff_vectorPotential _ _).mp
    (C.electromagneticPotential_isExtrema 𝓕)).2 η i
  rw [electromagneticPotential_electricField, map_zero, _root_.zero_apply, PiLp.zero_apply,
    mul_zero, zero_sub, ← magneticFieldDist_curl] at h
  rw [_root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
  exact neg_add_eq_zero.mp h

end Electromagnetism.CircularCoil

end

@[expose] public noncomputable section

namespace Electromagnetism
open Real MeasureTheory Matrix Set
open scoped Topology

namespace CircularCoil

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
  (C.offWirePotential 𝓕).magneticField 𝓕.c 0 (axisPoint z)

/-- The magnetic field obtained from the loop's potential has the same axial value at every time. -/
lemma offWirePotential_magneticField_onAxis (C : CircularCoil) (𝓕 : FreeSpace)
    (t : Time) (z : ℝ) :
    (C.offWirePotential 𝓕).magneticField 𝓕.c t (axisPoint z) =
      C.magneticFieldOnAxis 𝓕 z := by
  simp only [magneticFieldOnAxis, offWirePotential,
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
  simp only [magneticFieldOnAxis, offWirePotential,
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

The magnetic dipole moment is half the integral of `x × J`. The position coordinates alone
are not Schwartz test functions, so we multiply each by a smooth cutoff `χ` that is one
on the wire. Since the current only samples values on the wire, the result is independent
of the cutoff away from the loop.

-/

private lemma position_cross_deriv_position (C : CircularCoil) (θ : ℝ) :
    C.position θ ⨯ₑ₃ deriv C.position θ = EuclideanSpace.single 2 (C.radius ^ 2) := by
  rw [deriv_position]
  ext i
  fin_cases i <;> simp [position, crossProduct]
  nlinarith only [congrArg (C.radius ^ 2 * ·) (sin_sq_add_cos_sq θ)]

end CircularCoil

open Physlib Distribution SchwartzMap

/-- The magnetic moment of a spatial current weighted by a Schwartz function `χ`.
For example, the first component is half of `J₂(x₁ χ) - J₁(x₂ χ)` with zero-based indices. -/
def magneticDipoleMomentWithCutoff (J : (Space 3) →d[ℝ] EuclideanSpace ℝ (Fin 3))
    (χ : 𝓢(Space 3, ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  let M (i : Fin 3) := J (smulLeftCLM ℝ (Space.coordCLM i) χ)
  WithLp.toLp 2 fun i => (M (i + 1) (i + 2) - M (i + 2) (i + 1)) / 2

namespace CircularCoil

private lemma wireCurrent_smul_coord (C : CircularCoil) (χ : 𝓢(Space 3, ℝ))
    (hχ : ∀ θ, χ (C.wirePoint θ) = 1) (i j : Fin 3) :
    C.wireCurrent (smulLeftCLM ℝ (Space.coordCLM i) χ) j =
      C.current * ∫ θ in (0 : ℝ)..2 * π, C.position θ i * deriv C.position θ j := by
  have hw (θ : ℝ) : Space.coordCLM i (C.wirePoint θ) = C.position θ i := by
    rw [Space.coordCLM_apply, Space.coord_apply, Space.apply_eq_basis_repr_apply, wirePoint]
    simp
  rw [wireCurrent_apply]
  simp_rw [SchwartzMap.smulLeftCLM_apply_apply (Space.coordCLM i).hasTemperateGrowth,
    hχ, hw, smul_eq_mul, mul_one]
  have hp := (C.contDiff_position (n := 1)).continuous
  have ht := C.continuous_tangent
  have hi : IntervalIntegrable (fun θ => C.position θ i • deriv C.position θ)
      volume 0 (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 1
  simpa only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using
    ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm hi).symm

/-- Every cutoff equal to one on the wire gives the oriented area integral of the loop
multiplied by the current. -/
lemma magneticDipoleMomentWithCutoff_eq_integral (C : CircularCoil) (χ : 𝓢(Space 3, ℝ))
    (hχ : ∀ θ, χ (C.wirePoint θ) = 1) :
    magneticDipoleMomentWithCutoff C.wireCurrent χ =
      (C.current / 2) • ∫ θ in (0 : ℝ)..2 * π, C.position θ ⨯ₑ₃ deriv C.position θ := by
  have hp := (C.contDiff_position (n := 1)).continuous
  have ht := C.continuous_tangent
  have hi (i j : Fin 3) : IntervalIntegrable (fun θ => C.position θ i * deriv C.position θ j)
      volume 0 (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hc : IntervalIntegrable (fun θ => C.position θ ⨯ₑ₃ deriv C.position θ)
      volume 0 (2 * π) := by
    simp_rw [position_cross_deriv_position]
    exact intervalIntegrable_const
  ext i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hc
  simp only [EuclideanSpace.coe_proj] at h
  rw [PiLp.smul_apply, smul_eq_mul, ← h]
  fin_cases i <;> simp [magneticDipoleMomentWithCutoff, C.wireCurrent_smul_coord χ hχ,
    crossProduct, intervalIntegral.integral_sub (hi _ _) (hi _ _)] <;> ring

/-- A smooth cutoff equal to one up to the coil radius and zero beyond twice that radius. -/
def momentCutoff (C : CircularCoil) : 𝓢(Space 3, ℝ) :=
  let χ : ContDiffBump (axisPoint 0) :=
    ⟨C.radius, 2 * C.radius, C.radius_pos, by linarith [C.radius_pos]⟩
  χ.hasCompactSupport.toSchwartzMap χ.contDiff

lemma momentCutoff_wirePoint (C : CircularCoil) (θ : ℝ) :
    C.momentCutoff (C.wirePoint θ) = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, norm_axis_sub_wirePoint]
  simp [Real.sqrt_sq C.radius_pos.le]

/-- The magnetic dipole moment of the circular current distribution. -/
def magneticDipoleMoment (C : CircularCoil) : EuclideanSpace ℝ (Fin 3) :=
  magneticDipoleMomentWithCutoff C.wireCurrent C.momentCutoff

/-- The dipole moment reduces to the line integral of `r × dr` times `I / 2`. -/
lemma magneticDipoleMoment_eq_integral (C : CircularCoil) :
    C.magneticDipoleMoment =
      (C.current / 2) • ∫ θ in (0 : ℝ)..2 * π, C.position θ ⨯ₑ₃ deriv C.position θ :=
  C.magneticDipoleMomentWithCutoff_eq_integral C.momentCutoff C.momentCutoff_wirePoint

/-- The dipole moment is independent of how the cutoff is chosen away from the wire. -/
lemma magneticDipoleMomentWithCutoff_eq (C : CircularCoil) (χ : 𝓢(Space 3, ℝ))
    (hχ : ∀ θ, χ (C.wirePoint θ) = 1) :
    magneticDipoleMomentWithCutoff C.wireCurrent χ = C.magneticDipoleMoment := by
  rw [C.magneticDipoleMomentWithCutoff_eq_integral χ hχ, C.magneticDipoleMoment_eq_integral]

/-- The dipole moment points along the positive z-axis for a counterclockwise current
as seen from that axis, and reverses with the current. -/
lemma magneticDipoleMoment_eq (C : CircularCoil) :
    C.magneticDipoleMoment = EuclideanSpace.single 2 (C.current * (π * C.radius ^ 2)) := by
  simp_rw [magneticDipoleMoment_eq_integral, position_cross_deriv_position,
    intervalIntegral.integral_const]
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
