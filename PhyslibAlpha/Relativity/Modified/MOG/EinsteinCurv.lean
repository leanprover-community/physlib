/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.EinsteinCurv
public import PhyslibAlpha.Relativity.Modified.MOG.RicciCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Einstein tensor of the weak-field MOG metric

The diagonal Einstein components and off-diagonal vanishing of the weak-field MOG metric.

## i. Overview

Combining the Ricci components and Ricci scalar of the weak-field MOG metric gives the four
diagonal Einstein components and the vanishing of all off-diagonal components. The all-covariant
Einstein tensor is packaged as a real Lorentz tensor.

## ii. Key results

- `MOGTheory.weakFieldEinsteinTensor` : the all-covariant weak-field MOG Einstein tensor.
- `MOGTheory.weakField_einstein_*`, `MOGTheory.weakField_einsteinComp_eq_zero_of_ne` : the
  diagonal Einstein components and off-diagonal vanishing.

## iii. Table of contents

- A. Einstein tensor

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* J. W. Moffat, *A Modified Gravity and Its Consequences for the Solar System, Astrophysics and
  Cosmology*, *International Journal of Modern Physics D* 16, pp. 2075-2097 (2007), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0608074#page=2). [ref: Moffat2007MOG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open SpaceTime Metrics.Spherical
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor


/-!

## A. Einstein tensor

-/

/-- The all-covariant `(0, 2)` weak-field MOG Einstein tensor `G_{σν}`. -/
noncomputable def MOGTheory.weakFieldEinsteinTensor (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp
    (fun σ ν => (T.weakFieldCoordinateMetric G M).einsteinComp x σ ν)

/-- Standard-basis components of `MOGTheory.weakFieldEinsteinTensor` are the coordinate Einstein
components. -/
@[simp]
lemma MOGTheory.weakFieldEinsteinTensor_basis_repr_apply (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (T.weakFieldEinsteinTensor G M x) b =
      (T.weakFieldCoordinateMetric G M).einsteinComp x (b 0) (b 1) := by
  simp [MOGTheory.weakFieldEinsteinTensor]

/-- The time-time Einstein component of the weak-field MOG metric is
`G_{tt} = -2 (1 + 2 Φ) (Φ + r Φ')/r²`, where `Φ` is the MOG potential, `Φ'` its radial
derivative and `r` the radial coordinate. -/
lemma MOGTheory.weakField_einstein_tt (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).einsteinComp x (Sum.inl 0) (Sum.inl 0) =
      -2 * T.weakFieldMetricFn G M (radius x) *
        (T.potential G M (radius x) + radius x * T.acceleration G M (radius x)) /
        radius x ^ 2 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [einstein_tt (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn, MOGTheory.weakFieldMetricFn_eq_potential]
  field_simp [hx.1]
  ring

/-- The radial-radial Einstein component of the weak-field MOG metric is
`G_{rr} = 2 (Φ + r Φ')/(r² (1 + 2 Φ))`, where `Φ` is the MOG potential, `Φ'` its radial
derivative and `r` the radial coordinate. -/
lemma MOGTheory.weakField_einstein_rr (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).einsteinComp x (Sum.inr 0) (Sum.inr 0) =
      2 * (T.potential G M (radius x) + radius x * T.acceleration G M (radius x)) /
        (radius x ^ 2 * T.weakFieldMetricFn G M (radius x)) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  rw [einstein_rr (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn, MOGTheory.weakFieldMetricFn_eq_potential]
  field_simp [hx.1, hf0]
  ring

/-- The theta-theta Einstein component of the weak-field MOG metric is
`G_{θθ} = r² μ² α G M e^{-μr}/r = r μ² α G M e^{-μr}`, where `α`, `μ`, `G`, `M`, `r` are
the coupling, inverse range, gravitational constant, mass and radius. -/
lemma MOGTheory.weakField_einstein_thetatheta (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).einsteinComp x (Sum.inr 1) (Sum.inr 1) =
      radius x ^ 2 * (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x)) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [einstein_thetatheta (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_deriv G M hx, T.weakFieldMetric_deriv G M hx]
  field_simp [hx.1]
  ring

/-- The phi-phi Einstein component of the weak-field MOG metric is
`G_{φφ} = r² μ² α G M e^{-μr} sin²θ / r`, where `α`, `μ`, `G`, `M`, `r` are the coupling,
inverse range, gravitational constant, mass and radius, and `θ` is the polar angle. -/
lemma MOGTheory.weakField_einstein_phiphi (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).einsteinComp x (Sum.inr 2) (Sum.inr 2) =
      radius x ^ 2 * (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x)) *
        Real.sin (polar x) ^ 2 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [einstein_phiphi (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_deriv G M hx, T.weakFieldMetric_deriv G M hx]
  field_simp [hx.1]
  ring

/-- Every off-diagonal Einstein component of the weak-field MOG metric vanishes. -/
lemma MOGTheory.weakField_einsteinComp_eq_zero_of_ne (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (T.weakFieldMetric G M)).einsteinComp x σ ν = 0 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  exact einsteinComp_eq_zero_of_ne (T.weakFieldMetric G M) x hx hf.continuousAt
    (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
    (T.weakFieldMetric_deriv_differentiableAt G M hx) hσν

end MOG

end GeneralRelativity.Modified
