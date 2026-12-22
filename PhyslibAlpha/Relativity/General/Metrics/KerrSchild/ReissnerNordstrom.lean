/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.KerrSchild.Schwarzschild
import Mathlib.Tactic.Ring

/-!

# Reissner–Nordström spacetime in Kerr–Schild coordinates

The charged Reissner–Nordström metric written as the flat Minkowski metric plus the rank-one term
`(-2M/r + Q²/r²) k k` in Kerr–Schild Cartesian coordinates, with the same radial null covector as
Schwarzschild.

## i. Overview

Adding charge to the Schwarzschild Kerr–Schild metric only changes the scalar profile. The null
covector `k = dt + (x dx + y dy + z dz)/r` stays the same, while `H = -2M/r + Q²/r²` produces
`g_tt = 1 - 2M/r + Q²/r²`. Because the covector remains null, the rank-one inverse formula still
holds for every charge `Q`. The charged black hole therefore keeps the regular Kerr–Schild chart
at its horizons. The mass `M` and charge `Q` are in geometric units, with the speed of light set
to one, matching the convention of the other metric charts.

This file specializes the general Kerr–Schild construction to the charged static family,
complementing the neutral `schwarzschildMetric` case.

## ii. Key results

- `reissnerNordstromMetric` : the charged Reissner–Nordström metric as a `KerrSchildMetric 3`.
- `reissnerNordstromMetric_gComp_tt` : the time-time component `g_tt = 1 - 2M/r + Q²/r²`.
- `reissnerNordstromMetric_ginvComp_tt` : the inverse time-time component
  `g^{tt} = 1 + 2M/r - Q²/r²`.
- `reissnerNordstromMetric_H` : the profile `H = -2M/r + Q²/r²`.

## iii. Table of contents

- A. The charged Kerr–Schild metric
- B. Time-time components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3).
  [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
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

## A. The charged Kerr–Schild metric

The null covector and its null condition are inherited from the Schwarzschild chart, so the charge
enters only through the profile `H`.

-/

/-- The Reissner–Nordström metric of mass `M` and charge `Q` in Kerr–Schild Cartesian
coordinates, with the regular chart `r ≠ 0`. Mass and charge are in geometric units with the
speed of light set to one. -/
noncomputable def reissnerNordstromMetric (M Q : ℝ) : KerrSchildMetric 3 where
  H x := (-2 * M) / radius x + Q ^ 2 / radius x ^ 2
  k := nullCovector
  domain := {x | radius x ≠ 0}
  null x hx := nullCovector_null x hx

/-- The domain of the Reissner–Nordström Kerr–Schild chart is the set `r ≠ 0`. -/
@[simp]
lemma reissnerNordstromMetric_domain (M Q : ℝ) :
    (reissnerNordstromMetric M Q).domain = {x | radius x ≠ 0} := rfl

/-- The Reissner–Nordström profile is `H = -2M/r + Q²/r²`. -/
@[simp]
lemma reissnerNordstromMetric_H (M Q : ℝ) (x : SpaceTime 3) :
    (reissnerNordstromMetric M Q).H x = (-2 * M) / radius x + Q ^ 2 / radius x ^ 2 := rfl

/-- The Reissner–Nordström covector is the radial null covector `(1, x/r, y/r, z/r)`. -/
@[simp]
lemma reissnerNordstromMetric_k (M Q : ℝ) (x : SpaceTime 3) :
    (reissnerNordstromMetric M Q).k x = nullCovector x := rfl

/-!

## B. Time-time components

The charge adds the standard `Q²/r²` term to the time-time component and subtracts it from the
inverse time-time component.

-/

/-- The covariant time-time component of the Reissner–Nordström Kerr–Schild metric is
`g_tt = 1 - 2M/r + Q²/r²`. -/
lemma reissnerNordstromMetric_gComp_tt (M Q : ℝ) (x : SpaceTime 3) :
    (reissnerNordstromMetric M Q).gComp x (Sum.inl 0) (Sum.inl 0) =
      1 - 2 * M / radius x + Q ^ 2 / radius x ^ 2 := by
  rw [KerrSchildMetric.gComp_eq, reissnerNordstromMetric_H, reissnerNordstromMetric_k]
  simp only [nullCovector_inl, minkowskiMatrix.inl_0_inl_0, mul_one]
  ring

/-- The contravariant time-time component of the Reissner–Nordström Kerr–Schild metric is
`g^{tt} = 1 + 2M/r - Q²/r²`. -/
lemma reissnerNordstromMetric_ginvComp_tt (M Q : ℝ) (x : SpaceTime 3) :
    (reissnerNordstromMetric M Q).ginvComp x (Sum.inl 0) (Sum.inl 0) =
      1 + 2 * M / radius x - Q ^ 2 / radius x ^ 2 := by
  rw [KerrSchildMetric.ginvComp_eq, reissnerNordstromMetric_H]
  simp only [KerrSchildMetric.kRaised_eq, reissnerNordstromMetric_k, nullCovector_inl,
    minkowskiMatrix.inl_0_inl_0, mul_one]
  ring

end Metrics.KerrSchild

end GeneralRelativity
