/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.KerrSchild.ReissnerNordstrom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Kerr–Newman spacetime in Kerr–Schild coordinates

The rotating charged Kerr–Newman metric written as the flat Minkowski metric plus the rank-one
term `H k k` in Kerr–Schild Cartesian coordinates, with the oblate spheroidal radius and a null
covector with spin parameter `a`.

## i. Overview

The Kerr–Newman black hole of mass `M`, charge `Q` and spin `a` has a Kerr–Schild form built
from the oblate spheroidal radius `r`. The radius is defined by
`(x² + y²)/(r² + a²) + z²/r² = 1`, and the covector is

`k_μ = (1, (r x + a y)/(r² + a²), (r y - a x)/(r² + a²), z/r)`.

This covector stays null for the Minkowski metric at every point where `r ≠ 0`, and the profile

`H = r² (Q² - 2 M r) / (r⁴ + a² z²)`

produces `g_tt = 1 + H`. Because the covector is null, the general Kerr–Schild inverse formula
holds without inverting rational functions. The chart excludes only the disk `r = 0`, not the
horizons of Boyer–Lindquist coordinates. The Kerr metric is the neutral case `Q = 0`, and the
non-rotating limit `a = 0` recovers the Reissner–Nordström profile `H = -2M/r + Q²/r²`. Mass,
charge and spin are in geometric units with the speed of light set to one, matching the
convention of the other metric charts.

## ii. Key results

- `kerrRadiusSq`, `kerrRadius` : the oblate spheroidal radius `r²` and `r`.
- `kerrRadius_null_identity` : `(x² + y²)/(r² + a²) + z²/r² = 1` away from `r = 0`.
- `kerrSpatialCovector`, `kerrNullCovector` : the spatial part and the full null covector `k_μ`
  with spin parameter `a`.
- `kerrNewmanProfile`, `kerrNewmanProfile_charge_zero` : the rotating profile
  `H = r²(Q² - 2Mr)/(r⁴ + a² z²)` and its neutral Kerr limit `Q = 0`.
- `kerrNewmanMetric` : the Kerr–Newman metric as a `KerrSchildMetric 3`.
- `kerrNewmanMetric_gComp_tt`, `kerrNewmanMetric_ginvComp_tt` : the time-time components
  `g_tt = 1 + H` and `g^{tt} = 1 - H`.
- `kerrRadius_zero_spin`, `kerrNewmanProfile_zero_spin` : the non-rotating limit `a = 0`.

## iii. Table of contents

- A. The oblate spheroidal radius
- B. The null covector
- C. The Kerr–Newman metric and its time-time components
- D. Non-spinning limit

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

## A. The oblate spheroidal radius

The oblate spheroidal radius `r` is the nonnegative root of
`r⁴ - (x² + y² + z² - a²) r² - a² z² = 0`, written in closed form with a square root.

-/

/-- The discriminant `(ρ² - a²)² + 4 a² z²` of the quadratic equation that defines the oblate
spheroidal radius squared. -/
noncomputable def oblateDiscriminant (a : ℝ) (x : SpaceTime 3) : ℝ :=
  (radiusSq x - a ^ 2) ^ 2 + 4 * a ^ 2 * x (Sum.inr 2) ^ 2

/-- The discriminant is `(ρ² - a²)² + 4 a² z²`. -/
lemma oblateDiscriminant_eq (a : ℝ) (x : SpaceTime 3) :
    oblateDiscriminant a x = (radiusSq x - a ^ 2) ^ 2 + 4 * a ^ 2 * x (Sum.inr 2) ^ 2 := rfl

/-- The discriminant of the oblate spheroidal radius is nonnegative. -/
lemma oblateDiscriminant_nonneg (a : ℝ) (x : SpaceTime 3) :
    0 ≤ oblateDiscriminant a x := by
  rw [oblateDiscriminant_eq]
  have hsq : 0 ≤ (radiusSq x - a ^ 2) ^ 2 := sq_nonneg _
  have hz : 0 ≤ 4 * a ^ 2 * x (Sum.inr 2) ^ 2 := by positivity
  linarith

/-- The square root of the discriminant dominates the negative of `ρ² - a²`, so the oblate
radius squared is nonnegative. -/
lemma neg_sub_le_sqrt_oblateDiscriminant (a : ℝ) (x : SpaceTime 3) :
    -(radiusSq x - a ^ 2) ≤ Real.sqrt (oblateDiscriminant a x) := by
  apply Real.le_sqrt_of_sq_le
  rw [oblateDiscriminant_eq]
  have hsq : (-(radiusSq x - a ^ 2)) ^ 2 = (radiusSq x - a ^ 2) ^ 2 := by ring
  rw [hsq]
  have hz : 0 ≤ 4 * a ^ 2 * x (Sum.inr 2) ^ 2 := by positivity
  linarith

/-- The squared oblate spheroidal radius `r² = ((ρ² - a²) + √((ρ² - a²)² + 4 a² z²))/2`. -/
noncomputable def kerrRadiusSq (a : ℝ) (x : SpaceTime 3) : ℝ :=
  ((radiusSq x - a ^ 2) + Real.sqrt (oblateDiscriminant a x)) / 2

/-- The squared oblate spheroidal radius is `((ρ² - a²) + √((ρ² - a²)² + 4 a² z²))/2`. -/
lemma kerrRadiusSq_eq (a : ℝ) (x : SpaceTime 3) :
    kerrRadiusSq a x =
      ((radiusSq x - a ^ 2) + Real.sqrt (oblateDiscriminant a x)) / 2 := rfl

/-- The squared oblate spheroidal radius is nonnegative. -/
lemma kerrRadiusSq_nonneg (a : ℝ) (x : SpaceTime 3) : 0 ≤ kerrRadiusSq a x := by
  rw [kerrRadiusSq_eq]
  have h := neg_sub_le_sqrt_oblateDiscriminant a x
  linarith

/-- The oblate spheroidal radius `r = √(r²)`. -/
noncomputable def kerrRadius (a : ℝ) (x : SpaceTime 3) : ℝ :=
  Real.sqrt (kerrRadiusSq a x)

/-- The oblate spheroidal radius is the square root of the squared radius. -/
lemma kerrRadius_eq (a : ℝ) (x : SpaceTime 3) :
    kerrRadius a x = Real.sqrt (kerrRadiusSq a x) := rfl

/-- The square of the oblate spheroidal radius is `kerrRadiusSq`. -/
lemma kerrRadius_sq (a : ℝ) (x : SpaceTime 3) :
    kerrRadius a x ^ 2 = kerrRadiusSq a x :=
  Real.sq_sqrt (kerrRadiusSq_nonneg a x)

/-- The squared oblate spheroidal radius solves
`r⁴ - (ρ² - a²) r² - a² z² = 0`. -/
lemma kerrRadiusSq_quadratic (a : ℝ) (x : SpaceTime 3) :
    kerrRadiusSq a x ^ 2 - (radiusSq x - a ^ 2) * kerrRadiusSq a x
      - a ^ 2 * x (Sum.inr 2) ^ 2 = 0 := by
  rw [kerrRadiusSq_eq]
  have hsq : Real.sqrt (oblateDiscriminant a x) ^ 2 = oblateDiscriminant a x :=
    Real.sq_sqrt (oblateDiscriminant_nonneg a x)
  rw [oblateDiscriminant_eq] at hsq ⊢
  ring_nf at hsq ⊢
  nlinarith [hsq]

/-- The defining identity of the oblate spheroidal radius,
`(x² + y²)/(r² + a²) + z²/r² = 1`, away from `r = 0`. -/
lemma kerrRadius_null_identity (a : ℝ) (x : SpaceTime 3) (hr : kerrRadius a x ≠ 0) :
    (x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2) / (kerrRadius a x ^ 2 + a ^ 2)
      + x (Sum.inr 2) ^ 2 / kerrRadius a x ^ 2 = 1 := by
  have hR2 : kerrRadius a x ^ 2 = kerrRadiusSq a x := kerrRadius_sq a x
  have hquad := kerrRadiusSq_quadratic a x
  have hsum : radiusSq x =
      x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 + x (Sum.inr 2) ^ 2 := by
    simp [radiusSq, Fin.sum_univ_three]
  have hlt : 0 < kerrRadius a x :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  have hden : kerrRadius a x ^ 2 + a ^ 2 ≠ 0 := by
    have hpos : 0 < kerrRadius a x ^ 2 := pow_pos hlt 2
    have ha : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  have hpoly : kerrRadius a x ^ 2 * (kerrRadius a x ^ 2 + a ^ 2) =
      (x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2) * kerrRadius a x ^ 2
        + x (Sum.inr 2) ^ 2 * (kerrRadius a x ^ 2 + a ^ 2) := by
    rw [← hR2, hsum] at hquad
    nlinarith [hquad]
  field_simp [hr, hden]
  nlinarith [hpoly]

/-- In the non-rotating limit `a = 0`, the squared oblate spheroidal radius is the Euclidean
squared radius. -/
lemma kerrRadiusSq_zero_spin (x : SpaceTime 3) :
    kerrRadiusSq 0 x = radiusSq x := by
  have hsq : Real.sqrt (radiusSq x ^ 2) = radiusSq x := Real.sqrt_sq (radiusSq_nonneg x)
  rw [kerrRadiusSq_eq, oblateDiscriminant_eq]
  simp [hsq]

/-- In the non-rotating limit `a = 0`, the oblate spheroidal radius is the Euclidean radius. -/
lemma kerrRadius_zero_spin (x : SpaceTime 3) :
    kerrRadius 0 x = radius x := by
  rw [kerrRadius_eq, radius_eq, kerrRadiusSq_zero_spin]

/-!

## B. The null covector

The spin rotates the spatial directions `x` and `y` into each other. The defining identity of the
oblate radius then makes the spatial part a unit vector, so the covector is Minkowski-null.

-/

/-- The spatial part of the Kerr–Schild covector,
`((r x + a y)/(r² + a²), (r y - a x)/(r² + a²), z/r)`. -/
noncomputable def kerrSpatialCovector (a : ℝ) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(kerrRadius a x * x (Sum.inr 0) + a * x (Sum.inr 1)) / (kerrRadius a x ^ 2 + a ^ 2),
    (kerrRadius a x * x (Sum.inr 1) - a * x (Sum.inr 0)) / (kerrRadius a x ^ 2 + a ^ 2),
    x (Sum.inr 2) / kerrRadius a x]

/-- The `x` component of the spatial Kerr–Schild covector. -/
@[simp]
lemma kerrSpatialCovector_zero (a : ℝ) (x : SpaceTime 3) :
    kerrSpatialCovector a x 0 =
      (kerrRadius a x * x (Sum.inr 0) + a * x (Sum.inr 1)) / (kerrRadius a x ^ 2 + a ^ 2) :=
  rfl

/-- The `y` component of the spatial Kerr–Schild covector. -/
@[simp]
lemma kerrSpatialCovector_one (a : ℝ) (x : SpaceTime 3) :
    kerrSpatialCovector a x 1 =
      (kerrRadius a x * x (Sum.inr 1) - a * x (Sum.inr 0)) / (kerrRadius a x ^ 2 + a ^ 2) :=
  rfl

/-- The `z` component of the spatial Kerr–Schild covector. -/
@[simp]
lemma kerrSpatialCovector_two (a : ℝ) (x : SpaceTime 3) :
    kerrSpatialCovector a x 2 = x (Sum.inr 2) / kerrRadius a x := rfl

/-- The Kerr–Newman Kerr–Schild null covector `k_μ = (1, k_x, k_y, k_z)`. -/
noncomputable def kerrNullCovector (a : ℝ) (x : SpaceTime 3) : Fin 1 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => 1) (kerrSpatialCovector a x)

/-- The time component of the Kerr–Newman covector is `1`. -/
@[simp]
lemma kerrNullCovector_inl (a : ℝ) (x : SpaceTime 3) (i : Fin 1) :
    kerrNullCovector a x (Sum.inl i) = 1 := rfl

/-- The spatial components of the Kerr–Newman covector are the spatial covector. -/
@[simp]
lemma kerrNullCovector_inr (a : ℝ) (x : SpaceTime 3) (i : Fin 3) :
    kerrNullCovector a x (Sum.inr i) = kerrSpatialCovector a x i := rfl

/-- Away from `r = 0`, the spatial part of the covector has unit Euclidean norm. -/
lemma kerrSpatialCovector_sq_sum (a : ℝ) (x : SpaceTime 3) (hr : kerrRadius a x ≠ 0) :
    (∑ i : Fin 3, kerrSpatialCovector a x i ^ 2) = 1 := by
  have hlt : 0 < kerrRadius a x :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  have hden : kerrRadius a x ^ 2 + a ^ 2 ≠ 0 := by
    have hpos : 0 < kerrRadius a x ^ 2 := pow_pos hlt 2
    have ha : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  have hid := kerrRadius_null_identity a x hr
  have hxy : ((kerrRadius a x * x (Sum.inr 0) + a * x (Sum.inr 1)) /
        (kerrRadius a x ^ 2 + a ^ 2)) ^ 2
      + ((kerrRadius a x * x (Sum.inr 1) - a * x (Sum.inr 0)) /
        (kerrRadius a x ^ 2 + a ^ 2)) ^ 2
      = (x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2) / (kerrRadius a x ^ 2 + a ^ 2) := by
    field_simp [hden]
    ring
  have hz : (x (Sum.inr 2) / kerrRadius a x) ^ 2 =
      x (Sum.inr 2) ^ 2 / kerrRadius a x ^ 2 := by
    rw [div_pow]
  rw [Fin.sum_univ_three]
  simp only [kerrSpatialCovector_zero, kerrSpatialCovector_one, kerrSpatialCovector_two]
  rw [hxy, hz]
  exact hid

/-- The Kerr–Newman covector is null with respect to the Minkowski metric away from `r = 0`. -/
lemma kerrNullCovector_null (a : ℝ) (x : SpaceTime 3) (hr : kerrRadius a x ≠ 0) :
    (∑ μ, ∑ ν, minkowskiMatrix (d := 3) μ ν *
      kerrNullCovector a x μ * kerrNullCovector a x ν) = 0 := by
  rw [minkowski_quadratic_eq_time_sq_sub_spatial_sq]
  have hsum := kerrSpatialCovector_sq_sum a x hr
  simp only [kerrNullCovector_inl, kerrNullCovector_inr]
  simp [hsum]

/-!

## C. The Kerr–Newman metric and its time-time components

The profile carries both the mass and charge terms, and it reduces to the Kerr profile when the
charge vanishes. The general Kerr–Schild inverse formula then applies on the chart `r ≠ 0`.

-/

/-- The Kerr–Newman Kerr–Schild profile `H = r²(Q² - 2Mr)/(r⁴ + a² z²)`, where `M` is the
mass, `Q` the charge, `a` the spin and `r` the oblate spheroidal radius. -/
noncomputable def kerrNewmanProfile (M Q a : ℝ) (x : SpaceTime 3) : ℝ :=
  kerrRadius a x ^ 2 * (Q ^ 2 - 2 * M * kerrRadius a x) /
    (kerrRadius a x ^ 4 + a ^ 2 * x (Sum.inr 2) ^ 2)

/-- The defining formula for the Kerr–Newman profile. -/
lemma kerrNewmanProfile_eq (M Q a : ℝ) (x : SpaceTime 3) :
    kerrNewmanProfile M Q a x =
      kerrRadius a x ^ 2 * (Q ^ 2 - 2 * M * kerrRadius a x) /
        (kerrRadius a x ^ 4 + a ^ 2 * x (Sum.inr 2) ^ 2) := rfl

/-- The neutral Kerr limit `Q = 0` of the Kerr–Newman profile:
`H = -2Mr³/(r⁴ + a² z²)`. -/
lemma kerrNewmanProfile_charge_zero (M a : ℝ) (x : SpaceTime 3) :
    kerrNewmanProfile M 0 a x =
      (-2 * M * kerrRadius a x ^ 3) /
        (kerrRadius a x ^ 4 + a ^ 2 * x (Sum.inr 2) ^ 2) := by
  rw [kerrNewmanProfile_eq]
  ring

/-- The Kerr–Newman metric of mass `M`, charge `Q` and spin `a` in Kerr–Schild Cartesian
coordinates, with the regular chart `r ≠ 0`. Mass, charge and spin are in geometric units with
the speed of light set to one. -/
noncomputable def kerrNewmanMetric (M Q a : ℝ) : KerrSchildMetric 3 where
  H x := kerrNewmanProfile M Q a x
  k x := kerrNullCovector a x
  domain := {x | kerrRadius a x ≠ 0}
  null x hx := kerrNullCovector_null a x hx

/-- The domain of the Kerr–Newman Kerr–Schild chart is the set `r ≠ 0`. -/
@[simp]
lemma kerrNewmanMetric_domain (M Q a : ℝ) :
    (kerrNewmanMetric M Q a).domain = {x | kerrRadius a x ≠ 0} := rfl

/-- The Kerr–Newman profile is `H = r²(Q² - 2Mr)/(r⁴ + a² z²)`. -/
@[simp]
lemma kerrNewmanMetric_H (M Q a : ℝ) (x : SpaceTime 3) :
    (kerrNewmanMetric M Q a).H x = kerrNewmanProfile M Q a x := rfl

/-- The Kerr–Newman covector is `k_μ = (1, k_x, k_y, k_z)`. -/
@[simp]
lemma kerrNewmanMetric_k (M Q a : ℝ) (x : SpaceTime 3) :
    (kerrNewmanMetric M Q a).k x = kerrNullCovector a x := rfl

/-- The covariant time-time component of the Kerr–Newman Kerr–Schild metric is `g_tt = 1` plus
the Kerr–Newman profile `H`. -/
lemma kerrNewmanMetric_gComp_tt (M Q a : ℝ) (x : SpaceTime 3) :
    (kerrNewmanMetric M Q a).gComp x (Sum.inl 0) (Sum.inl 0) =
      1 + kerrNewmanProfile M Q a x := by
  rw [KerrSchildMetric.gComp_eq, kerrNewmanMetric_H, kerrNewmanMetric_k]
  simp only [kerrNullCovector_inl, minkowskiMatrix.inl_0_inl_0, mul_one]

/-- The contravariant time-time component of the Kerr–Newman Kerr–Schild metric is `g^{tt} = 1`
minus the Kerr–Newman profile `H`. -/
lemma kerrNewmanMetric_ginvComp_tt (M Q a : ℝ) (x : SpaceTime 3) :
    (kerrNewmanMetric M Q a).ginvComp x (Sum.inl 0) (Sum.inl 0) =
      1 - kerrNewmanProfile M Q a x := by
  rw [KerrSchildMetric.ginvComp_eq, kerrNewmanMetric_H]
  simp only [KerrSchildMetric.kRaised_eq, kerrNewmanMetric_k, kerrNullCovector_inl,
    minkowskiMatrix.inl_0_inl_0, mul_one]

/-!

## D. Non-spinning limit

Setting the spin to zero removes the rotation of the covector and turns the oblate radius into the
Euclidean radius, so the profile becomes the Reissner–Nordström profile `-2M/r + Q²/r²`.

-/

/-- In the non-rotating limit `a = 0`, the Kerr–Newman profile is the Reissner–Nordström profile
`H = -2M/r + Q²/r²`. -/
lemma kerrNewmanProfile_zero_spin (M Q : ℝ) (x : SpaceTime 3) (hr : radius x ≠ 0) :
    kerrNewmanProfile M Q 0 x = (-2 * M) / radius x + Q ^ 2 / radius x ^ 2 := by
  have hR : kerrRadius 0 x = radius x := kerrRadius_zero_spin x
  rw [kerrNewmanProfile_eq, hR]
  field_simp [hr]
  ring

end Metrics.KerrSchild

end GeneralRelativity
