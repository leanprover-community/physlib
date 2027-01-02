/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RicciCurv
public import PhyslibAlpha.Relativity.Modified.MOG.RiemannCurv
public import PhyslibAlpha.Relativity.Modified.MOG.WeakFieldDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Ricci tensor and Ricci scalar of the weak-field MOG metric

The diagonal Ricci components, off-diagonal vanishing and Ricci scalar of the weak-field MOG metric.

## i. Overview

Contracting the mixed Riemann components of the weak-field MOG metric gives its diagonal
Ricci components, the vanishing of off-diagonal components, and the Ricci scalar in terms of the
potential, acceleration and screened Yukawa correction. The all-covariant Ricci tensor is packaged
as a real Lorentz tensor.

## ii. Key results

- `MOGTheory.weakFieldRicciTensor` : the all-covariant weak-field MOG Ricci tensor.
- `MOGTheory.weakField_ricci_*`, `MOGTheory.weakField_ricciComp_eq_zero_of_ne` : the Ricci
  components and off-diagonal vanishing.
- `MOGTheory.weakField_ricciScalar` : the Ricci scalar.

## iii. Table of contents

- A. Ricci tensor and Ricci scalar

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

## A. Ricci tensor and Ricci scalar

-/

/-- The all-covariant `(0, 2)` weak-field MOG Ricci tensor `Ric_{σν}`. -/
noncomputable def MOGTheory.weakFieldRicciTensor (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp
    (fun σ ν => (T.weakFieldCoordinateMetric G M).ricciComp x σ ν)

/-- Standard-basis components of `MOGTheory.weakFieldRicciTensor` are the coordinate Ricci
components. -/
@[simp]
lemma MOGTheory.weakFieldRicciTensor_basis_repr_apply (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (T.weakFieldRicciTensor G M x) b =
      (T.weakFieldCoordinateMetric G M).ricciComp x (b 0) (b 1) := by
  simp [MOGTheory.weakFieldRicciTensor]

/-- The time-time Ricci component of the weak-field MOG metric is
`Ric_{tt} = (1 + 2 Φ) μ² α G M e^{-μr}/r`, where `Φ` is the MOG potential and `α`, `μ`, `G`,
`M`, `r` are the coupling, inverse range, gravitational constant, mass and radius. -/
lemma MOGTheory.weakField_ricci_tt (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).ricciComp x (Sum.inl 0) (Sum.inl 0) =
      T.weakFieldMetricFn G M (radius x) *
        (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x)) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  rw [ricci_tt (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_deriv G M hx, T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  field_simp [hx.1, hf0]
  ring

/-- The radial-radial Ricci component of the weak-field MOG metric is
`Ric_{rr} = -μ² α G M e^{-μr}/(r (1 + 2 Φ))`, where `Φ` is the MOG potential and `α`, `μ`, `G`,
`M`, `r` are the coupling, inverse range, gravitational constant, mass and radius. -/
lemma MOGTheory.weakField_ricci_rr (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).ricciComp x (Sum.inr 0) (Sum.inr 0) =
      -(T.μ.val ^ 2 * T.yukawaCorrection G M (radius x)) /
        T.weakFieldMetricFn G M (radius x) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  rw [ricci_rr (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_deriv G M hx, T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  field_simp [hx.1, hf0]
  ring

/-- The theta-theta Ricci component of the weak-field MOG metric is
`Ric_{θθ} = -2 (Φ + r Φ')`, where `Φ` is the MOG potential, `Φ'` its radial derivative and `r`
the radial coordinate. -/
lemma MOGTheory.weakField_ricci_thetatheta (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).ricciComp x (Sum.inr 1) (Sum.inr 1) =
      -2 * (T.potential G M (radius x) +
        radius x * T.acceleration G M (radius x)) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [ricci_thetatheta (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1,
    T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn, MOGTheory.weakFieldMetricFn_eq_potential]
  ring

/-- The phi-phi Ricci component of the weak-field MOG metric is
`Ric_{φφ} = -2 (Φ + r Φ') sin²θ`, where `Φ` is the MOG potential, `Φ'` its radial derivative,
`r` the radial coordinate and `θ` the polar angle. -/
lemma MOGTheory.weakField_ricci_phiphi (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).ricciComp x (Sum.inr 2) (Sum.inr 2) =
      -2 * (T.potential G M (radius x) +
        radius x * T.acceleration G M (radius x)) * Real.sin (polar x) ^ 2 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [ricci_phiphi (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1,
    T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn, MOGTheory.weakFieldMetricFn_eq_potential]
  ring

/-- Every off-diagonal Ricci component of the weak-field MOG metric vanishes. -/
lemma MOGTheory.weakField_ricciComp_eq_zero_of_ne (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) {σ ν : Fin 1 ⊕ Fin 3} (hσν : σ ≠ ν) :
    (toCoordinateMetric (T.weakFieldMetric G M)).ricciComp x σ ν = 0 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  exact ricciComp_eq_zero_of_ne (T.weakFieldMetric G M) x hx hf.continuousAt
    (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
    (T.weakFieldMetric_deriv_differentiableAt G M hx) hσν

/-- The Ricci scalar of the weak-field MOG metric is
`R = -2 μ² α G M e^{-μr}/r - 4 Φ'/r - 4 Φ/r²`, where `Φ` is the MOG potential, `Φ'` its
radial derivative and `α`, `μ`, `G`, `M`, `r` are the coupling, inverse range, gravitational
constant, mass and radius. -/
lemma MOGTheory.weakField_ricciScalar (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).ricciScalar x =
      -2 * (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x)) -
        4 * T.acceleration G M (radius x) / radius x -
        4 * T.potential G M (radius x) / radius x ^ 2 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [ricciScalar_eq (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_deriv G M hx, T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn, MOGTheory.weakFieldMetricFn_eq_potential]
  field_simp [hx.1]
  ring

end MOG

end GeneralRelativity.Modified
