/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RiemannCurv
public import PhyslibAlpha.Relativity.Modified.MOG.WeakFieldDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Riemann components of the weak-field MOG metric

The seven independent mixed Riemann components of the weak-field MOG metric.

## i. Overview

Substituting the derivative and second-derivative identities of the weak-field metric into
the static spherical Riemann components expresses them in terms of the MOG potential,
acceleration and screened Yukawa correction. The curvature is packaged both as the mixed-index
`(1, 3)` real Lorentz tensor `R^ρ_{σμν}` and as the all-covariant `(0, 4)` tensor `R_{ρσμν}`.

## ii. Key results

- `MOGTheory.weakFieldRiemannTensor`, `MOGTheory.weakFieldCovariantRiemannTensor` : the
  mixed-index and covariant weak-field MOG Riemann tensors.
- `MOGTheory.weakField_riemann_*` : the seven independent Riemann components.

## iii. Table of contents

- A. Riemann components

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


/-- The derivative of `f f'/2` for the weak-field metric function, using its second derivative. -/
private lemma MOGTheory.weakFieldMetricFn_deriv_mul_deriv (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun s : ℝ => T.weakFieldMetricFn G M s *
      deriv (fun t : ℝ => T.weakFieldMetricFn G M t) s / 2) r =
      2 * T.acceleration G M r ^ 2 +
        T.weakFieldMetricFn G M r *
          (T.μ.val ^ 2 * T.yukawaCorrection G M r - (2 / r) * T.acceleration G M r) := by
  have hf : HasDerivAt (fun s : ℝ => T.weakFieldMetricFn G M s)
      (2 * T.acceleration G M r) r :=
    T.weakFieldMetricFn_hasDerivAt G M r hr
  have hf' : HasDerivAt (deriv (fun s : ℝ => T.weakFieldMetricFn G M s))
      (2 * (T.μ.val ^ 2 * T.yukawaCorrection G M r - (2 / r) * T.acceleration G M r)) r := by
    have h := (T.weakFieldMetricFn_deriv_differentiableAt G M hr).hasDerivAt
    rw [T.weakFieldMetricFn_deriv_deriv G M hr] at h
    exact h
  have hderiv := ((hf.mul hf').div_const 2).deriv
  simp only [Pi.mul_apply] at hderiv
  rw [hderiv, T.weakFieldMetricFn_deriv G M r hr]
  ring

/-- The derivative of `f f'/2` for the weak-field metric's coordinate-metric function. -/
private lemma MOGTheory.weakFieldMetric_deriv_mul_deriv (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {x : SpaceTime 3}
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    deriv (fun s : ℝ => (T.weakFieldMetric G M).metricFn s *
      deriv (T.weakFieldMetric G M).metricFn s / 2) (radius x) =
      2 * T.acceleration G M (radius x) ^ 2 +
        T.weakFieldMetricFn G M (radius x) *
          (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x) -
            (2 / radius x) * T.acceleration G M (radius x)) :=
  T.weakFieldMetricFn_deriv_mul_deriv G M hx.1

/-!

## A. Riemann components

-/

/-- The mixed-index `(1, 3)` weak-field MOG Riemann tensor `R^ρ_{σμν}`. -/
noncomputable def MOGTheory.weakFieldRiemannTensor (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    ℝT[3, .up, .down, .down, .down] :=
  (T.weakFieldCoordinateMetric G M).riemann x

/-- Standard-basis components of `MOGTheory.weakFieldRiemannTensor` are the coordinate Riemann
components. -/
@[simp]
lemma MOGTheory.weakFieldRiemannTensor_basis_repr_apply (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.up, .down, .down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.up, .down, .down, .down]).repr
        (T.weakFieldRiemannTensor G M x) b =
      (T.weakFieldCoordinateMetric G M).riemannComp x (b 0) (b 1) (b 2) (b 3) := by
  simp [MOGTheory.weakFieldRiemannTensor]

/-- The all-covariant `(0, 4)` weak-field MOG Riemann tensor `R_{ρσμν}`. -/
noncomputable def MOGTheory.weakFieldCovariantRiemannTensor (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3) :
    ℝT[3, .down, .down, .down, .down] :=
  (T.weakFieldCoordinateMetric G M).covariantRiemann x

/-- Standard-basis components of `MOGTheory.weakFieldCovariantRiemannTensor` are the covariant
coordinate Riemann components. -/
@[simp]
lemma MOGTheory.weakFieldCovariantRiemannTensor_basis_repr_apply (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down, .down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down, .down, .down]).repr
        (T.weakFieldCovariantRiemannTensor G M x) b =
      (T.weakFieldCoordinateMetric G M).covariantRiemannComp x
        (b 0) (b 1) (b 2) (b 3) := by
  simp [MOGTheory.weakFieldCovariantRiemannTensor]

/-- The time-radial-time-radial component of the weak-field MOG Riemann tensor is
`R^t_{rtr} = (2 Φ'/r - μ² α G M e^{-μr}/r) / (1 + 2 Φ)`, where `Φ` is the MOG potential,
`Φ'` its radial derivative, and `α`, `μ`, `G`, `M`, `r` are the coupling, inverse range,
gravitational constant, mass and radius. -/
lemma MOGTheory.weakField_riemann_ttrtr (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      (2 * T.acceleration G M (radius x) / radius x -
          T.μ.val ^ 2 * T.yukawaCorrection G M (radius x)) /
        T.weakFieldMetricFn G M (radius x) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  rw [riemann_tr_tr (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  field_simp [hf0]
  ring

/-- The radial-time-time-radial component of the weak-field MOG Riemann tensor is
`R^r_{ttr} = -(1 + 2 Φ) (μ² α G M e^{-μr}/r - 2 Φ'/r)`, where `Φ` is the MOG potential,
`Φ'` its radial derivative, and `α`, `μ`, `G`, `M`, `r` are the coupling, inverse range,
gravitational constant, mass and radius. -/
lemma MOGTheory.weakField_riemann_rttr (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inr 0) (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) =
      -T.weakFieldMetricFn G M (radius x) *
        (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x) -
          (2 / radius x) * T.acceleration G M (radius x)) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  have hf0 : T.weakFieldMetricFn G M (radius x) ≠ 0 := hx.2.1
  rw [riemann_rt_tr (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1
      (T.weakFieldMetric_deriv_differentiableAt G M hx),
    T.weakFieldMetric_deriv_mul_deriv G M hx, T.weakFieldMetric_deriv G M hx]
  field_simp [hf0]
  ring

/-- The radial-theta-theta-radial component of the weak-field MOG Riemann tensor is
`R^r_{θθr} = r Φ'`, where `r` is the radial coordinate and `Φ'` is the radial derivative of
the MOG potential. -/
lemma MOGTheory.weakField_riemann_rthetathetar (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) =
      radius x * T.acceleration G M (radius x) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [riemann_rtheta_thetar (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1,
    T.weakFieldMetric_deriv G M hx]
  ring

/-- The radial-phi-phi-radial component of the weak-field MOG Riemann tensor is
`R^r_{φφr} = r Φ' sin²θ`, where `r` is the radial coordinate, `θ` the polar angle and `Φ'`
the radial derivative of the MOG potential. -/
lemma MOGTheory.weakField_riemann_rphiphiphir (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) =
      radius x * T.acceleration G M (radius x) * Real.sin (polar x) ^ 2 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [riemann_rphi_phir (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1,
    T.weakFieldMetric_deriv G M hx]
  ring

/-- The theta-time-theta-time component of the weak-field MOG Riemann tensor is
`R^θ_{tθt} = -(1 + 2 Φ) Φ'/r`, where `Φ` is the MOG potential, `Φ'` its radial derivative and
`r` the radial coordinate. -/
lemma MOGTheory.weakField_riemann_thetathetat (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) (Sum.inr 1) =
      -(T.weakFieldMetricFn G M (radius x) * T.acceleration G M (radius x) / radius x) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [riemann_thetat_ttheta (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1,
    T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  ring

/-- The phi-time-phi-time component of the weak-field MOG Riemann tensor is
`R^φ_{tφt} = -(1 + 2 Φ) Φ'/r`, where `Φ` is the MOG potential, `Φ'` its radial derivative and
`r` the radial coordinate. -/
lemma MOGTheory.weakField_riemann_phiphit (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) (x : SpaceTime 3) (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inr 2) (Sum.inl 0) (Sum.inl 0) (Sum.inr 2) =
      -(T.weakFieldMetricFn G M (radius x) * T.acceleration G M (radius x) / radius x) := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [riemann_phit_tphi (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1,
    T.weakFieldMetric_deriv G M hx]
  simp only [MOGTheory.weakFieldMetric_metricFn]
  ring

/-- The theta-phi-theta-phi component of the weak-field MOG Riemann tensor is
`R^θ_{φθφ} = -2 Φ sin²θ`, where `Φ` is the MOG potential and `θ` the polar angle. -/
lemma MOGTheory.weakField_riemann_thetaphiphitheta (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) (x : SpaceTime 3)
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    (toCoordinateMetric (T.weakFieldMetric G M)).riemannComp x
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      -2 * T.potential G M (radius x) * Real.sin (polar x) ^ 2 := by
  have hf := T.weakFieldMetric_differentiableAt G M hx
  rw [riemann_thetaphi_thetaphi (T.weakFieldMetric G M) x hx hf.continuousAt
      (T.weakFieldMetric_eventually_differentiableAt G M hx) hf hx.2.1]
  simp only [MOGTheory.weakFieldMetric_metricFn, MOGTheory.weakFieldMetricFn_eq_potential]
  ring

end MOG

end GeneralRelativity.Modified
