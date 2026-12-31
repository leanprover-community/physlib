/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.MOND.Basic
public import PhyslibAlpha.Relativity.Modified.MOND.PointMass

/-!

# Extended spherical sources in MOND

The MOND field, enclosed flux, and deep-MOND circular speed of a spherical source.

## i. Overview

For a spherically symmetric source with enclosed mass `M(r)`, the Newtonian acceleration is
`newtonianAcceleration G (M r) r`. The standard-MOND field reduces directly to the point-mass
field evaluated at the enclosed mass `M(r)`, inheriting its interpolating relation and
enclosed-flux identity, while in the deep-MOND regime its circular speed satisfies
`v² = √(G M(r) a₀)`.

## ii. Key results

- `sphericalNewtonianAcceleration`, `MONDTheory.standardSphericalField` : the Newtonian
  acceleration and standard-MOND field of an extended spherical source.
- `MONDTheory.standardSphericalField_relation`, `MONDTheory.standardSphericalField_flux` : the
  MOND relation and enclosed flux `r² μ(g/a₀) g = G M(r)`.
- `MONDTheory.circularSpeedSq_deepMONDAcceleration_spherical` : the deep-MOND circular speed
  squared.

## iii. Table of contents

- A. Extended spherical sources

## iv. References

* Jacob Bekenstein and Mordehai Milgrom, *Does the Missing Mass Problem Signal the Breakdown of
  Newtonian Gravity?*, *The Astrophysical Journal* 286, pp. 7-14 (1984), Sec. II
  (https://doi.org/10.1086/162570). [ref: BekensteinMilgrom1984]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* 15, 10 (2012),
  Sec. 6.1 (https://arxiv.org/pdf/1112.3960#page=40). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open GeneralRelativity.Modified.Common

/-!

## A. Extended spherical sources

The enclosed-mass specialization of `newtonianAcceleration` and `MONDTheory.standardPointMassField`
for a spherically symmetric mass profile `M : ℝ → ℝ`.

-/

/-- Newtonian acceleration `newtonianAcceleration G (M r) r` of an extended spherical source with
enclosed mass profile `M`. -/
noncomputable def sphericalNewtonianAcceleration (G : GravitationalConstant)
    (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  newtonianAcceleration G (M r) r

lemma sphericalNewtonianAcceleration_eq (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) :
    sphericalNewtonianAcceleration G M r = newtonianAcceleration G (M r) r := rfl

/-- The standard-MOND field `T.standardPointMassField G (M r) r` of an extended spherical source
with enclosed mass profile `M`. -/
noncomputable def MONDTheory.standardSphericalField (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  T.standardPointMassField G (M r) r

lemma MONDTheory.standardSphericalField_eq (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ → ℝ) (r : ℝ) :
    T.standardSphericalField G M r = T.standardPointMassField G (M r) r := rfl

/-- For positive acceleration scale `T.a0.val` and nonnegative enclosed mass `M r`,
`T.standardSphericalField G M r` satisfies `T.Relation standardMu` with source
`sphericalNewtonianAcceleration G M r`. -/
lemma MONDTheory.standardSphericalField_relation (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0.val)
    (hM : 0 ≤ M r) :
    T.Relation standardMu (T.standardSphericalField G M r)
      (sphericalNewtonianAcceleration G M r) :=
  T.standardPointMassField_relation G (M r) r ha0 hM

/-- The enclosed spherical flux of `T.standardSphericalField G M r` equals `G.val * M r` at every
nonzero radius `r`. -/
lemma MONDTheory.standardSphericalField_flux (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0.val)
    (hM : 0 ≤ M r) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (T.standardSphericalField G M r / T.a0.val) *
      T.standardSphericalField G M r) = (G : ℝ) * M r :=
  T.standardPointMassField_flux G (M r) r ha0 hM hr

/-- For a spherical source with nonnegative enclosed mass `M r` at positive radius `r`, the
deep-MOND squared circular speed equals `√(G.val * M r * T.a0.val)`. -/
lemma MONDTheory.circularSpeedSq_deepMONDAcceleration_spherical (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0.val)
    (hM : 0 ≤ M r) (hr : 0 < r) :
    circularSpeedSq (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r =
      Real.sqrt ((G : ℝ) * M r * T.a0.val) := by
  have hgN := newtonianAcceleration_nonneg G hM r
  have hvnonneg : 0 ≤ circularSpeedSq
      (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r := by
    rw [circularSpeedSq_eq]
    exact mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hflat : circularSpeedSq
      (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r ^ 2 =
      (G : ℝ) * M r * T.a0.val := by
    rw [circularSpeedSq_eq, sphericalNewtonianAcceleration_eq]
    exact T.flat_rotation G (M r) r hr.ne' (mul_nonneg ha0.le hgN)
  rw [← hflat, Real.sqrt_sq hvnonneg]

end MOND

end GeneralRelativity.Modified
