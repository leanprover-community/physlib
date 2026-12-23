/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.KerrSchild.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Schwarzschild spacetime in Kerr–Schild coordinates

The Schwarzschild metric written as the flat Minkowski metric plus the rank-one term
`(-2M/r) k k` in Kerr–Schild Cartesian coordinates, with a covector `k` parallel to the
outgoing null rays.

## i. Overview

In Kerr–Schild Cartesian coordinates the Schwarzschild metric keeps the flat spatial background
and adds a single rank-one null term. The covector `k = dt + (x dx + y dy + z dz)/r` is null for
the Minkowski metric, and the profile `H = -2M/r` gives `g_tt = 1 - 2M/r`. The Kerr–Schild
construction then supplies the exact inverse on the chart `r ≠ 0`: the flat inverse metric minus
`H` times the raised covector squared. The mass `M` is in geometric units, with the speed of light
set to one, matching the convention of the other metric charts.

Unlike Boyer–Lindquist coordinates, the chart is regular at the horizon `r = 2M`: the only excluded
surface is the curvature singularity `r = 0`. This is the reason the Kerr–Schild form is useful for
rotating black holes, where the Boyer–Lindquist components have rational singularities at the
horizon.

## ii. Key results

- `radius`, `radiusSq` : the Euclidean radius `r` of the spatial coordinates.
- `nullCovector` : the null covector `k_μ = (1, x/r, y/r, z/r)`.
- `schwarzschildMetric` : the Schwarzschild metric as a `KerrSchildMetric 3`.
- `schwarzschildMetric_gComp_tt` : the time-time component `g_tt = 1 - 2M/r`.
- `schwarzschildMetric_ginvComp_tt` : the inverse time-time component `g^{tt} = 1 + 2M/r`.
- `horizon_mem_domain` : the horizon `r = 2M` is inside the regular chart.

## iii. Table of contents

- A. The radius and the null covector
- B. The Schwarzschild Kerr–Schild metric
- C. Components and the horizon

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 11 and Ch. 12.
  [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 31 and Ch. 33.
  [ref: mtw_1973_gravitation]
* T. Adamo and E. T. Newman, *The Kerr–Newman metric: A Review* (2014), Sec. 3,
  Kerr–Schild coordinates (https://arxiv.org/pdf/1410.6626#page=16).
  [ref: adamo_newman_2014_kerr_newman]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.KerrSchild

open SpaceTime

/-!

## A. The radius and the null covector

The radius is read from the three spatial slots `Sum.inr 0`, `Sum.inr 1`, `Sum.inr 2` of
`SpaceTime 3`, and the null covector points along the outgoing radial null direction.

-/

/-- The squared Euclidean radius `r² = x² + y² + z²` of the spatial coordinates. -/
noncomputable def radiusSq (x : SpaceTime 3) : ℝ :=
  ∑ i : Fin 3, x (Sum.inr i) ^ 2

/-- The squared radius is the sum of the squared spatial coordinates. -/
lemma radiusSq_eq (x : SpaceTime 3) : radiusSq x = ∑ i : Fin 3, x (Sum.inr i) ^ 2 := rfl

/-- The squared Euclidean radius is nonnegative. -/
lemma radiusSq_nonneg (x : SpaceTime 3) : 0 ≤ radiusSq x := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x (Sum.inr i))

/-- The Euclidean radius `r = √(x² + y² + z²)` of the spatial coordinates. -/
noncomputable def radius (x : SpaceTime 3) : ℝ :=
  Real.sqrt (radiusSq x)

/-- The Euclidean radius is the square root of the squared radius. -/
lemma radius_eq (x : SpaceTime 3) : radius x = Real.sqrt (radiusSq x) := rfl

/-- The square of the Euclidean radius is the sum of the squared spatial coordinates. -/
lemma radius_sq (x : SpaceTime 3) : radius x ^ 2 = radiusSq x :=
  Real.sq_sqrt (radiusSq_nonneg x)

/-- The null Kerr–Schild covector `k_μ = (1, x/r, y/r, z/r)` of Schwarzschild coordinates. -/
noncomputable def nullCovector (x : SpaceTime 3) : Fin 1 ⊕ Fin 3 → ℝ
  | Sum.inl _ => 1
  | Sum.inr i => x (Sum.inr i) / radius x

/-- The time component of the null covector is `1`. -/
@[simp]
lemma nullCovector_inl (x : SpaceTime 3) (i : Fin 1) : nullCovector x (Sum.inl i) = 1 := rfl

/-- The spatial components of the null covector are `x/r`, `y/r` and `z/r`. -/
@[simp]
lemma nullCovector_inr (x : SpaceTime 3) (i : Fin 3) :
    nullCovector x (Sum.inr i) = x (Sum.inr i) / radius x := rfl

/-- The squared spatial norms of the radial unit vector sum to one away from the origin. -/
lemma sum_sq_div_radius_eq (x : SpaceTime 3) (hx : radius x ≠ 0) :
    (∑ i : Fin 3, (x (Sum.inr i) / radius x) ^ 2) = 1 := by
  have hsum : (∑ i : Fin 3, (x (Sum.inr i) / radius x) ^ 2) =
      radiusSq x / radius x ^ 2 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, radiusSq_eq]
  rw [hsum, ← radius_sq]
  exact div_self (pow_ne_zero 2 hx)

/-- The null covector is null with respect to the Minkowski metric away from the origin. -/
lemma nullCovector_null (x : SpaceTime 3) (hx : radius x ≠ 0) :
    (∑ μ, ∑ ν, minkowskiMatrix (d := 3) μ ν *
      nullCovector x μ * nullCovector x ν) = 0 := by
  rw [minkowski_quadratic_eq_time_sq_sub_spatial_sq]
  have hsum := sum_sq_div_radius_eq x hx
  simp [nullCovector_inl, nullCovector_inr, hsum]

/-!

## B. The Schwarzschild Kerr–Schild metric

The profile `H = -2M/r` turns the flat time-time entry into `g_tt = 1 - 2M/r` and leaves the
inverse with the opposite sign on the rank-one term.

-/

/-- The Schwarzschild metric of mass `M` in Kerr–Schild Cartesian coordinates, with the regular
chart `r ≠ 0`. Mass is in geometric units with the speed of light set to one. -/
noncomputable def schwarzschildMetric (M : ℝ) : KerrSchildMetric 3 where
  H x := (-2 * M) / radius x
  k := nullCovector
  domain := {x | radius x ≠ 0}
  null x hx := nullCovector_null x hx

/-- The domain of the Schwarzschild Kerr–Schild chart is the set `r ≠ 0`. -/
@[simp]
lemma schwarzschildMetric_domain (M : ℝ) :
    (schwarzschildMetric M).domain = {x | radius x ≠ 0} := rfl

/-- The Schwarzschild profile is `H = -2M/r`. -/
@[simp]
lemma schwarzschildMetric_H (M : ℝ) (x : SpaceTime 3) :
    (schwarzschildMetric M).H x = (-2 * M) / radius x := rfl

/-- The Schwarzschild covector is `k_μ = (1, x/r, y/r, z/r)`. -/
@[simp]
lemma schwarzschildMetric_k (M : ℝ) (x : SpaceTime 3) :
    (schwarzschildMetric M).k x = nullCovector x := rfl

/-!

## C. Components and the horizon

The time-time component vanishes at the horizon while the inverse time-time component stays
finite, so the Kerr–Schild chart covers the horizon without a coordinate singularity.

-/

/-- The covariant time-time component of the Schwarzschild Kerr–Schild metric is
`g_tt = 1 - 2M/r`. -/
lemma schwarzschildMetric_gComp_tt (M : ℝ) (x : SpaceTime 3) :
    (schwarzschildMetric M).gComp x (Sum.inl 0) (Sum.inl 0) = 1 - 2 * M / radius x := by
  rw [KerrSchildMetric.gComp_eq, schwarzschildMetric_H, schwarzschildMetric_k]
  simp only [nullCovector_inl, minkowskiMatrix.inl_0_inl_0, mul_one]
  ring

/-- The contravariant time-time component of the Schwarzschild Kerr–Schild metric is
`g^{tt} = 1 + 2M/r`. -/
lemma schwarzschildMetric_ginvComp_tt (M : ℝ) (x : SpaceTime 3) :
    (schwarzschildMetric M).ginvComp x (Sum.inl 0) (Sum.inl 0) = 1 + 2 * M / radius x := by
  rw [KerrSchildMetric.ginvComp_eq, schwarzschildMetric_H]
  simp only [KerrSchildMetric.kRaised_eq, schwarzschildMetric_k, nullCovector_inl,
    minkowskiMatrix.inl_0_inl_0, mul_one]
  ring

/-- A point on the horizon `r = 2M` belongs to the regular chart when `M ≠ 0`. -/
lemma horizon_mem_domain (M : ℝ) (x : SpaceTime 3) (hM : M ≠ 0) (hx : radius x = 2 * M) :
    x ∈ (schwarzschildMetric M).domain := by
  rw [schwarzschildMetric_domain, Set.mem_ofPred_eq, hx]
  exact mul_ne_zero two_ne_zero hM

end Metrics.KerrSchild

end GeneralRelativity
