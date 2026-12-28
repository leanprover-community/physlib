/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Christoffel
public import PhyslibAlpha.Relativity.Modified.MOG.WeakFieldDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Christoffel symbols of the weak-field MOG metric

The nine nonvanishing Christoffel symbols of the weak-field MOG metric.

## i. Overview

The weak-field metric is diagonal and static, so its Levi-Civita connection has nine
nonvanishing symbols. Substituting `f' = 2 Φ'` into the static spherical Christoffel table gives
them in terms of the MOG potential and acceleration. The connection coefficients are also packaged
as a mixed-index `(1, 2)` real Lorentz tensor for tensor-level contractions.

## ii. Key results

- `MOGTheory.weakFieldChristoffelTensor` : the weak-field MOG Christoffel table as an
  `ℝT[3, .up, .down, .down]` tensor.
- `MOGTheory.weakField_christoffel_*` : the nine nonvanishing symbols in terms of `Φ`, `Φ'`
  and the radial coordinate.

## iii. Table of contents

- A. Christoffel symbols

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

## A. Christoffel symbols

-/

/-- The weak-field MOG Christoffel symbols as a mixed-index `(1, 2)` real Lorentz tensor. -/
noncomputable def MOGTheory.weakFieldChristoffelTensor (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    ℝT[3, .up, .down, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.up, .down, .down]
    fun b => (T.weakFieldCoordinateMetric G M).christoffel x (b 0) (b 1) (b 2)

/-- Standard-basis components of `MOGTheory.weakFieldChristoffelTensor` are the weak-field
Christoffel symbols. -/
lemma MOGTheory.weakFieldChristoffelTensor_basis_repr_apply (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.up, .down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.up, .down, .down]).repr
        (T.weakFieldChristoffelTensor G M x) b =
      (T.weakFieldCoordinateMetric G M).christoffel x (b 0) (b 1) (b 2) := by
  rw [← Tensor.componentMap_eq_repr, MOGTheory.weakFieldChristoffelTensor,
    Tensor.componentMap_ofComponents]

/-- The time-time-radial component of the weak-field MOG Christoffel symbol is
`Γ^t_{tr} = Φ'/(1 + 2 Φ)`, where `Φ` is the MOG potential and `Φ'` is its radial derivative
(the inward radial acceleration). -/
lemma MOGTheory.weakField_christoffel_ttr (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
      T.acceleration G M (radius x) / T.weakFieldMetricFn G M (radius x) := by
  have hf : DifferentiableAt ℝ (T.weakFieldMetric G M).metricFn (radius x) :=
    (T.weakFieldMetric_hasDerivAt G M hx).differentiableAt
  rw [christoffel_ttr (T.weakFieldMetric G M) x hx hf, T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  field_simp [hf0]

/-- The radial-time-time component of the weak-field MOG Christoffel symbol is
`Γ^r_{tt} = (1 + 2 Φ) Φ'`, where `Φ` is the MOG potential and `Φ'` is its radial derivative
(the inward radial acceleration). -/
lemma MOGTheory.weakField_christoffel_rtt (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) =
      T.weakFieldMetricFn G M (radius x) * T.acceleration G M (radius x) := by
  have hf : DifferentiableAt ℝ (T.weakFieldMetric G M).metricFn (radius x) :=
    (T.weakFieldMetric_hasDerivAt G M hx).differentiableAt
  rw [christoffel_rtt (T.weakFieldMetric G M) x hx hf, T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  ring

/-- The radial-radial-radial component of the weak-field MOG Christoffel symbol is
`Γ^r_{rr} = -Φ'/(1 + 2 Φ)`, where `Φ` is the MOG potential and `Φ'` is its radial derivative
(the inward radial acceleration). -/
lemma MOGTheory.weakField_christoffel_rrr (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) =
      -(T.acceleration G M (radius x) / T.weakFieldMetricFn G M (radius x)) := by
  have hf : DifferentiableAt ℝ (T.weakFieldMetric G M).metricFn (radius x) :=
    (T.weakFieldMetric_hasDerivAt G M hx).differentiableAt
  rw [christoffel_rrr (T.weakFieldMetric G M) x hx hf, T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  field_simp [hf0]

/-- The radial-theta-theta component of the weak-field MOG Christoffel symbol is
`Γ^r_{θθ} = -r (1 + 2 Φ)`, where `r` is the radial coordinate and `Φ` is the MOG potential. -/
lemma MOGTheory.weakField_christoffel_rthetatheta (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) =
      -(radius x * T.weakFieldMetricFn G M (radius x)) :=
  christoffel_rthetatheta (T.weakFieldMetric G M) x hx

/-- The radial-phi-phi component of the weak-field MOG Christoffel symbol is
`Γ^r_{φφ} = -r (1 + 2 Φ) sin²θ`, where `r` is the radial coordinate, `θ` the polar angle and
`Φ` the MOG potential. -/
lemma MOGTheory.weakField_christoffel_rphiphi (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) =
      -(radius x * T.weakFieldMetricFn G M (radius x) * Real.sin (polar x) ^ 2) :=
  christoffel_rphiphi (T.weakFieldMetric G M) x

/-- The theta-radial-theta component of the weak-field MOG Christoffel symbol is
`Γ^θ_{rθ} = 1/r`, where `r` is the radial coordinate. -/
lemma MOGTheory.weakField_christoffel_thetathetar (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      1 / radius x :=
  christoffel_thetathetar (T.weakFieldMetric G M) x hx

/-- The theta-phi-phi component of the weak-field MOG Christoffel symbol is
`Γ^θ_{φφ} = -sin θ cos θ`, where `θ` is the polar angle. -/
lemma MOGTheory.weakField_christoffel_thetaphiphi (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) =
      -(Real.sin (polar x) * Real.cos (polar x)) :=
  christoffel_thetaphiphi (T.weakFieldMetric G M) x hx

/-- The phi-radial-phi component of the weak-field MOG Christoffel symbol is
`Γ^φ_{rφ} = 1/r`, where `r` is the radial coordinate. -/
lemma MOGTheory.weakField_christoffel_phiphir (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      1 / radius x :=
  christoffel_phiphir (T.weakFieldMetric G M) x hx

/-- The phi-theta-phi component of the weak-field MOG Christoffel symbol is
`Γ^φ_{θφ} = cos θ / sin θ`, where `θ` is the polar angle. -/
lemma MOGTheory.weakField_christoffel_phiphitheta (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).christoffel x
        (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      Real.cos (polar x) / Real.sin (polar x) :=
  christoffel_phiphitheta (T.weakFieldMetric G M) x hx

end MOG

end GeneralRelativity.Modified
