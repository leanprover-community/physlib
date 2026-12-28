/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.Relativity.Modified.MOG.Basic
public import PhyslibAlpha.Relativity.Modified.MOG.WeakFieldMetric
public import PhyslibAlpha.Relativity.Modified.MOG.YukawaKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Derivatives of the weak-field MOG metric

The radial derivatives and differentiability of the weak-field MOG metric function.

## i. Overview

The derivative of the weak-field metric function is twice the MOG acceleration, its second
derivative follows from the screened radial Poisson identity, and these identities are recorded
both for the metric function and at a regular point of the packaged coordinate metric.

## ii. Key results

- `MOGTheory.weakFieldMetricFn_deriv`, `MOGTheory.weakFieldMetricFn_deriv_deriv` : first and
  second derivatives of the metric function.
- `MOGTheory.weakFieldMetric_deriv`, `MOGTheory.weakFieldMetric_deriv_deriv` : the same at a
  regular point.
- `MOGTheory.weakFieldMetric_differentiableAt` : differentiability at a regular point.

## iii. Table of contents

- A. Derivatives of the weak-field metric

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
open scoped SpaceTime


/-!

## A. Derivatives of the weak-field metric

-/

/-- The derivative of the weak-field metric function is twice the MOG inward acceleration. -/
lemma MOGTheory.weakFieldMetricFn_hasDerivAt (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => T.weakFieldMetricFn G M s) (2 * T.acceleration G M r) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).add
    ((T.hasDerivAt_potential G M r hr).const_mul 2)
  convert h using 1
  · funext s
    simp only [MOGTheory.weakFieldMetricFn_eq_potential, Pi.add_apply]
  · simp only [MOGTheory.acceleration]
    ring

/-- The derivative of the weak-field metric function is twice the MOG acceleration. -/
lemma MOGTheory.weakFieldMetricFn_deriv (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => T.weakFieldMetricFn G M s) r = 2 * T.acceleration G M r :=
  (T.weakFieldMetricFn_hasDerivAt G M r hr).deriv

/-- The derivative of the weak-field metric function is differentiable away from the origin. -/
lemma MOGTheory.weakFieldMetricFn_deriv_differentiableAt (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (fun s : ℝ => T.weakFieldMetricFn G M s)) r := by
  have heq : deriv (fun s : ℝ => T.weakFieldMetricFn G M s) =ᶠ[nhds r]
      fun s : ℝ => 2 * T.acceleration G M s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [T.weakFieldMetricFn_deriv G M s hs]
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => 2 * T.acceleration G M s) r :=
    (differentiableAt_const 2).mul (T.differentiableAt_acceleration G M hr)
  exact hdiff.congr_of_eventuallyEq heq

/-- The weak-field metric function is differentiable on a neighbourhood away from the origin. -/
lemma MOGTheory.weakFieldMetricFn_eventually_differentiableAt (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ (fun t : ℝ => T.weakFieldMetricFn G M t) s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
  exact (T.weakFieldMetricFn_hasDerivAt G M s hs).differentiableAt

/-- The second derivative of the weak-field metric function follows from the screened Poisson
identities for the potential and acceleration. -/
lemma MOGTheory.weakFieldMetricFn_deriv_deriv (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s : ℝ => T.weakFieldMetricFn G M s)) r =
      2 * (T.μ.val ^ 2 * T.yukawaCorrection G M r - (2 / r) * T.acceleration G M r) := by
  have hpotdiff : DifferentiableAt ℝ (deriv (fun s : ℝ => T.potential G M s)) r := by
    have hacc_eq : deriv (fun s : ℝ => T.potential G M s) =ᶠ[nhds r]
        fun s : ℝ => T.acceleration G M s := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
      exact (T.acceleration_eq_deriv_potential G M s hs).symm
    exact (T.differentiableAt_acceleration G M hr).congr_of_eventuallyEq hacc_eq
  have hderiv_eq : deriv (fun s : ℝ => T.weakFieldMetricFn G M s) =ᶠ[nhds r]
      fun s : ℝ => 2 * deriv (fun t : ℝ => T.potential G M t) s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [T.weakFieldMetricFn_deriv G M s hs, T.acceleration_eq_deriv_potential G M s hs]
  rw [Filter.EventuallyEq.deriv_eq hderiv_eq, (hpotdiff.hasDerivAt.const_mul 2).deriv,
    T.deriv_deriv_potential G M r hr]

/-- A basic regularity hypothesis gives the derivative of the metric function. -/
lemma MOGTheory.weakFieldMetric_hasDerivAt (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) {x : SpaceTime 3} (hx : x ∈ regular (T.weakFieldMetric G M)) :
    HasDerivAt (T.weakFieldMetric G M).metricFn
      (2 * T.acceleration G M (radius x)) (radius x) :=
  T.weakFieldMetricFn_hasDerivAt G M (radius x) hx.1

/-- The derivative of the weak-field metric function at a regular point. -/
lemma MOGTheory.weakFieldMetric_deriv (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) {x : SpaceTime 3} (hx : x ∈ regular (T.weakFieldMetric G M)) :
    deriv (T.weakFieldMetric G M).metricFn (radius x) = 2 * T.acceleration G M (radius x) :=
  T.weakFieldMetricFn_deriv G M (radius x) hx.1

/-- Differentiability of the derivative of the weak-field metric function. -/
lemma MOGTheory.weakFieldMetric_deriv_differentiableAt (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {x : SpaceTime 3}
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    DifferentiableAt ℝ (deriv (T.weakFieldMetric G M).metricFn) (radius x) :=
  T.weakFieldMetricFn_deriv_differentiableAt G M hx.1

/-- Eventual differentiability of the weak-field metric function near a regular point. -/
lemma MOGTheory.weakFieldMetric_eventually_differentiableAt (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {x : SpaceTime 3}
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ (T.weakFieldMetric G M).metricFn s :=
  T.weakFieldMetricFn_eventually_differentiableAt G M hx.1

/-- The second derivative of the weak-field metric function at a regular point. -/
lemma MOGTheory.weakFieldMetric_deriv_deriv (T : MOGTheory) (G : GravitationalConstant)
    (M : ℝ) {x : SpaceTime 3} (hx : x ∈ regular (T.weakFieldMetric G M)) :
    deriv (deriv (T.weakFieldMetric G M).metricFn) (radius x) =
      2 * (T.μ.val ^ 2 * T.yukawaCorrection G M (radius x) -
        (2 / radius x) * T.acceleration G M (radius x)) :=
  T.weakFieldMetricFn_deriv_deriv G M hx.1

/-- Regularity gives differentiability of the weak-field metric function. -/
lemma MOGTheory.weakFieldMetric_differentiableAt (T : MOGTheory)
    (G : GravitationalConstant) (M : ℝ) {x : SpaceTime 3}
    (hx : x ∈ regular (T.weakFieldMetric G M)) :
    DifferentiableAt ℝ (T.weakFieldMetric G M).metricFn (radius x) :=
  (T.weakFieldMetric_hasDerivAt G M hx).differentiableAt

end MOG

end GeneralRelativity.Modified
