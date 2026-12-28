/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.MOND.Basic
public import PhyslibAlpha.Relativity.Modified.MOND.StandardMOND
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Extended spherical sources in MOND

The MOND field, enclosed flux, and deep-MOND circular speed of a spherical source.

## i. Overview

For a spherically symmetric source with enclosed mass `M(r)`, the Newtonian acceleration is
`G M(r) / r²`. The standard-MOND field satisfies the same interpolating relation and enclosed-flux
identity as the point-mass case, and in the deep-MOND regime its circular speed is
`v² = √(G M(r) a₀)`.

## ii. Key results

- `sphericalNewtonianAcceleration`, `MONDTheory.standardSphericalField` : the Newtonian
  acceleration and standard-MOND field of an extended spherical source.
- `MONDTheory.standardSphericalField_flux` : the enclosed flux `r² μ(g/a₀) g = G M(r)`.
- `MONDTheory.spherical_deepMOND_circularSpeedSq` : the deep-MOND circular speed squared.

## iii. Table of contents

- A. Extended spherical sources

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II.
  [ref: Milgrom1983a]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics: Implications for Galaxies*, *The
  Astrophysical Journal* 270, pp. 371-383 (1983), Sec. II. [ref: Milgrom1983b]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics: Implications for Galaxy Systems*,
  *The Astrophysical Journal* 270, pp. 384-389 (1983). [ref: Milgrom1983c]
* Jacob Bekenstein and Mordehai Milgrom, *Does the Missing Mass Problem Signal the Breakdown of
  Newtonian Gravity?*, *The Astrophysical Journal* 286, pp. 7-14 (1984), Sec. II.
  [ref: BekensteinMilgrom1984]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 5-6
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open GeneralRelativity.Modified.Common

/-!

## A. Extended spherical sources

For a spherically symmetric source with enclosed mass `M(r)`, the Newtonian acceleration is
`G M(r) / r²`. The standard-MOND field satisfies the same interpolating relation and enclosed-flux
identity as the point-mass case, and in the deep-MOND regime its circular speed is
`v² = √(G M(r) a₀)`.

-/

/-- Newtonian acceleration `G M(r) / r²` of an extended spherical source with enclosed mass
`M(r)`. -/
noncomputable def sphericalNewtonianAcceleration (G : GravitationalConstant)
    (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  (G : ℝ) * M r / r ^ 2

/-- Evaluation of the spherical Newtonian acceleration. -/
lemma sphericalNewtonianAcceleration_eq (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) :
    sphericalNewtonianAcceleration G M r = (G : ℝ) * M r / r ^ 2 := rfl

/-- The standard-MOND field of an extended spherical source:
`standardMONDAcceleration (G M(r) / r²)`. -/
noncomputable def MONDTheory.standardSphericalField (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  T.standardMONDAcceleration (sphericalNewtonianAcceleration G M r)

/-- Evaluation of the standard-MOND field of an extended spherical source. -/
lemma MONDTheory.standardSphericalField_eq (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ → ℝ) (r : ℝ) :
    T.standardSphericalField G M r =
      T.standardMONDAcceleration (sphericalNewtonianAcceleration G M r) := rfl

/-- The standard-MOND field of an extended spherical source satisfies the MOND relation with
Newtonian source `G M(r) / r²`. -/
lemma MONDTheory.standardSphericalField_relation (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0.val)
    (hM : 0 ≤ M r) :
    T.Relation standardMu (T.standardSphericalField G M r)
      (sphericalNewtonianAcceleration G M r) := by
  rw [MONDTheory.standardSphericalField_eq]
  apply T.standardMONDAcceleration_relation ha0
  exact div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)

/-- The enclosed spherical flux of the extended-source standard-MOND field is `r² μ(g / a₀) g =
G M(r)`. -/
lemma MONDTheory.standardSphericalField_flux (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0.val)
    (hM : 0 ≤ M r) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (T.standardSphericalField G M r / T.a0.val) *
      T.standardSphericalField G M r) = (G : ℝ) * M r := by
  have hrel := T.standardSphericalField_relation G M r ha0 hM
  have hfield : standardMu (T.standardSphericalField G M r / T.a0.val) *
      T.standardSphericalField G M r = sphericalNewtonianAcceleration G M r := by
    simpa [MONDTheory.Relation] using hrel
  rw [hfield, sphericalNewtonianAcceleration_eq]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- Deep-MOND circular speed squared of an extended spherical source: `v² = √(G M(r) a₀)`. -/
lemma MONDTheory.spherical_deepMOND_circularSpeedSq (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ → ℝ) (r : ℝ) (ha0 : 0 < T.a0.val)
    (hM : 0 ≤ M r) (hr : 0 < r) :
    circularSpeedSq (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r =
      Real.sqrt ((G : ℝ) * M r * T.a0.val) := by
  have hgN : 0 ≤ (G : ℝ) * M r / r ^ 2 :=
    div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)
  have hvnonneg : 0 ≤ circularSpeedSq
      (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r := by
    rw [circularSpeedSq_eq]
    exact mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hflat : (circularSpeedSq
      (T.deepMONDAcceleration (sphericalNewtonianAcceleration G M r)) r) ^ 2 =
      (G : ℝ) * M r * T.a0.val := by
    simpa [circularSpeedSq_eq, sphericalNewtonianAcceleration_eq, newtonianAcceleration_eq,
      mul_assoc, mul_left_comm, mul_comm] using
      T.flat_rotation G (M r) r hr.ne' (mul_nonneg ha0.le hgN)
  rw [← hflat, Real.sqrt_sq hvnonneg]

end MOND

end GeneralRelativity.Modified
