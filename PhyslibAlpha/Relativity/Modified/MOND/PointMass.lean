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

# The standard-MOND point mass and transition scale

The standard-MOND point-mass field, its enclosed flux, and the MOND transition radius.

## i. Overview

The standard-MOND point-mass field is `standardMONDAcceleration (G M / r²)`. At the transition
radius `r_M = √(G M / a₀)`, where the Newtonian acceleration equals `a₀`, the Newtonian circular
speed already obeys the baryonic Tully–Fisher relation `v⁴ = G M a₀`, matching the deep-MOND
rotation speed.

## ii. Key results

- `MONDTheory.standardPointMassField`, `MONDTheory.standardPointMassField_relation`,
  `MONDTheory.standardPointMassField_flux` : the explicit standard-MOND point-mass field, its
  MOND relation, and its enclosed flux `r² μ(g/a₀) g = G M`.
- `MONDTheory.transitionRadius`, `MONDTheory.newtonianAcceleration_transitionRadius`,
  `MONDTheory.circularSpeedSq_transitionRadius`,
  `MONDTheory.circularSpeedSq_transitionRadius_sq` : the MOND transition radius where `g_N = a₀`
  and the baryonic Tully–Fisher relation at that radius.

## iii. Table of contents

- A. Standard-MOND point mass and transition scale

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
* Mordehai Milgrom, *A Modification of the Newtonian Dynamics: Implications for Galaxies*, *The
  Astrophysical Journal* 270, pp. 371-383 (1983), Sec. II
  (https://doi.org/10.1086/161131). [ref: Milgrom1983b]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* 15, 10 (2012),
  Sec. 5.1 (https://arxiv.org/pdf/1112.3960#page=32). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open GeneralRelativity.Modified.Common

/-!

## A. Standard-MOND point mass and transition scale

The point-mass standard-MOND field, its constant enclosed flux `G M`, and the transition radius
`r_M = √(G M / a₀)` where the Newtonian acceleration crosses `a₀`.

-/

/-- The explicit standard-MOND point-mass field
`T.standardMONDAcceleration (newtonianAcceleration G M r)`. -/
noncomputable def MONDTheory.standardPointMassField (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) : ℝ :=
  T.standardMONDAcceleration (newtonianAcceleration G M r)

lemma MONDTheory.standardPointMassField_eq (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) :
    T.standardPointMassField G M r =
      T.standardMONDAcceleration (newtonianAcceleration G M r) := rfl

/-- For positive acceleration scale `T.a0.val` and nonnegative mass `M`,
`T.standardPointMassField G M r` satisfies `T.Relation standardMu` with Newtonian source
`newtonianAcceleration G M r`. -/
lemma MONDTheory.standardPointMassField_relation (T : MONDTheory)
    (G : GravitationalConstant) (M r : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) :
    T.Relation standardMu (T.standardPointMassField G M r) (newtonianAcceleration G M r) := by
  rw [MONDTheory.standardPointMassField_eq]
  exact T.standardMONDAcceleration_relation ha0 (newtonianAcceleration_nonneg G hM r)

/-- The enclosed spherical flux of `T.standardPointMassField G M r` is constant and equals
`G.val * M` at every nonzero radius `r`. -/
lemma MONDTheory.standardPointMassField_flux (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (T.standardPointMassField G M r / T.a0.val) *
      T.standardPointMassField G M r) = (G : ℝ) * M := by
  have hrel := T.standardPointMassField_relation G M r ha0 hM
  rw [MONDTheory.relation_iff, newtonianAcceleration_eq] at hrel
  rw [hrel]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- The MOND transition radius `√(G.val * M / T.a0.val)` where the Newtonian acceleration equals
the MOND acceleration scale `T.a0.val`. -/
noncomputable def MONDTheory.transitionRadius (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ) : ℝ :=
  Real.sqrt ((G : ℝ) * M / T.a0.val)

lemma MONDTheory.transitionRadius_eq (T : MONDTheory) (G : GravitationalConstant) (M : ℝ) :
    T.transitionRadius G M = Real.sqrt ((G : ℝ) * M / T.a0.val) := rfl

/-- For positive acceleration scale `T.a0.val` and positive mass `M`, the transition radius
`T.transitionRadius G M` is positive. -/
lemma MONDTheory.transitionRadius_pos (T : MONDTheory) (G : GravitationalConstant) (M : ℝ)
    (ha0 : 0 < T.a0.val) (hM : 0 < M) : 0 < T.transitionRadius G M := by
  rw [MONDTheory.transitionRadius_eq]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos G.pos hM) ha0)

/-- For positive acceleration scale `T.a0.val` and nonnegative mass `M`, the square of
`T.transitionRadius G M` equals `G.val * M / T.a0.val`. -/
lemma MONDTheory.transitionRadius_sq (T : MONDTheory) (G : GravitationalConstant) (M : ℝ)
    (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) :
    T.transitionRadius G M ^ 2 = (G : ℝ) * M / T.a0.val := by
  rw [MONDTheory.transitionRadius_eq]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (le_of_lt ha0))

/-- At `T.transitionRadius G M`, the Newtonian acceleration equals the MOND acceleration scale
`T.a0.val`. -/
lemma MONDTheory.newtonianAcceleration_transitionRadius (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 < M) :
    newtonianAcceleration G M (T.transitionRadius G M) = T.a0.val := by
  rw [newtonianAcceleration_eq, T.transitionRadius_sq G M ha0 hM.le]
  have hGM : (G : ℝ) * M ≠ 0 := mul_ne_zero G.pos.ne' hM.ne'
  field_simp [ha0.ne', hGM]

/-- At `T.transitionRadius G M`, the Newtonian squared circular speed equals
`√(G.val * M * T.a0.val)`. -/
lemma MONDTheory.circularSpeedSq_transitionRadius (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 < M) :
    circularSpeedSq (newtonianAcceleration G M (T.transitionRadius G M))
        (T.transitionRadius G M) =
      Real.sqrt ((G : ℝ) * M * T.a0.val) := by
  rw [T.newtonianAcceleration_transitionRadius G M ha0 hM,
    circularSpeedSq_eq, MONDTheory.transitionRadius_eq]
  calc
    T.a0.val * Real.sqrt ((G : ℝ) * M / T.a0.val)
        = Real.sqrt (T.a0.val ^ 2) * Real.sqrt ((G : ℝ) * M / T.a0.val) := by
            rw [Real.sqrt_sq ha0.le]
    _ = Real.sqrt (T.a0.val ^ 2 * ((G : ℝ) * M / T.a0.val)) := by
            rw [← Real.sqrt_mul (sq_nonneg T.a0.val)]
    _ = Real.sqrt ((G : ℝ) * M * T.a0.val) := by
            congr 1
            field_simp [ha0.ne']

/-- At `T.transitionRadius G M`, the square of the Newtonian squared circular speed obeys the
baryonic Tully–Fisher relation `G.val * M * T.a0.val`. -/
lemma MONDTheory.circularSpeedSq_transitionRadius_sq (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 < M) :
    circularSpeedSq (newtonianAcceleration G M (T.transitionRadius G M))
        (T.transitionRadius G M) ^ 2 = (G : ℝ) * M * T.a0.val := by
  rw [T.circularSpeedSq_transitionRadius G M ha0 hM]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg (le_of_lt G.pos) hM.le) ha0.le)

end MOND

end GeneralRelativity.Modified
