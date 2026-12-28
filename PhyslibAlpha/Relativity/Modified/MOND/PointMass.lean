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

- `MONDTheory.standardPointMassField`, `MONDTheory.standardPointMassField_flux` : the explicit
  standard-MOND point-mass field and its enclosed flux `r² μ(g/a₀) g = G M`.
- `MONDTheory.transitionRadius`, `MONDTheory.transition_circularSpeedSq_fourth` : the MOND
  transition radius where `g_N = a₀` and the baryonic Tully–Fisher relation at that radius.

## iii. Table of contents

- A. Standard-MOND point mass and transition scale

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

## A. Standard-MOND point mass and transition scale

The standard-MOND point-mass field is `standardMONDAcceleration (G M / r²)`. At the transition
radius `r_M = √(G M / a₀)`, where the Newtonian acceleration equals `a₀`, the Newtonian circular
speed already obeys the baryonic Tully–Fisher relation `v⁴ = G M a₀`, matching the deep-MOND
rotation speed.

-/

/-- The explicit standard-MOND point-mass field `standardMONDAcceleration (G M / r²)`. -/
noncomputable def MONDTheory.standardPointMassField (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) : ℝ :=
  T.standardMONDAcceleration (newtonianAcceleration G M r)

/-- Evaluation of the standard-MOND point-mass field. -/
lemma MONDTheory.standardPointMassField_eq (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) :
    T.standardPointMassField G M r =
      T.standardMONDAcceleration (newtonianAcceleration G M r) := rfl

/-- The standard-MOND point-mass field satisfies the MOND relation with the shared standard
interpolating function and Newtonian source `G M / r²`. -/
lemma MONDTheory.standardPointMassField_relation (T : MONDTheory)
    (G : GravitationalConstant) (M r : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) :
    T.Relation standardMu (T.standardPointMassField G M r) (newtonianAcceleration G M r) := by
  rw [MONDTheory.standardPointMassField_eq]
  apply T.standardMONDAcceleration_relation ha0
  exact div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (sq_nonneg r)

/-- The enclosed spherical flux of the standard-MOND point-mass field is constant and equals
`G M`. -/
lemma MONDTheory.standardPointMassField_flux (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) (hr : r ≠ 0) :
    r ^ 2 * (standardMu (T.standardPointMassField G M r / T.a0.val) *
      T.standardPointMassField G M r) = (G : ℝ) * M := by
  have hrel := T.standardPointMassField_relation G M r ha0 hM
  have hfield : standardMu (T.standardPointMassField G M r / T.a0.val) *
      T.standardPointMassField G M r = (G : ℝ) * M / r ^ 2 := by
    simpa [MONDTheory.Relation, newtonianAcceleration_eq] using hrel
  rw [hfield]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2]

/-- The MOND transition radius `r_M = √(G M / a₀)`, where the Newtonian acceleration `G M / r²`
equals the MOND acceleration scale `a₀`. -/
noncomputable def MONDTheory.transitionRadius (T : MONDTheory) (G : GravitationalConstant)
    (M : ℝ) : ℝ :=
  Real.sqrt ((G : ℝ) * M / T.a0.val)

/-- Evaluation of the MOND transition radius. -/
lemma MONDTheory.transitionRadius_eq (T : MONDTheory) (G : GravitationalConstant) (M : ℝ) :
    T.transitionRadius G M = Real.sqrt ((G : ℝ) * M / T.a0.val) := rfl

/-- For positive `M`, the transition radius is positive. -/
lemma MONDTheory.transitionRadius_pos (T : MONDTheory) (G : GravitationalConstant) (M : ℝ)
    (ha0 : 0 < T.a0.val) (hM : 0 < M) : 0 < T.transitionRadius G M := by
  rw [MONDTheory.transitionRadius_eq]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos G.pos hM) ha0)

/-- The square of the transition radius is `G M / a₀`. -/
lemma MONDTheory.transitionRadius_sq (T : MONDTheory) (G : GravitationalConstant) (M : ℝ)
    (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) :
    T.transitionRadius G M ^ 2 = (G : ℝ) * M / T.a0.val := by
  rw [MONDTheory.transitionRadius_eq]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt G.pos) hM) (le_of_lt ha0))

/-- At the transition radius the Newtonian acceleration equals the MOND acceleration scale `a₀`. -/
lemma MONDTheory.newtonianAcceleration_transitionRadius (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 < M) :
    newtonianAcceleration G M (T.transitionRadius G M) = T.a0.val := by
  rw [newtonianAcceleration_eq, T.transitionRadius_sq G M ha0 hM.le]
  have hGM : (G : ℝ) * M ≠ 0 := mul_ne_zero G.pos.ne' hM.ne'
  field_simp [ha0.ne', hGM]

/-- The circular speed squared at the transition radius:
`v² = a₀ r_M = √(G M a₀)`. -/
lemma MONDTheory.transition_circularSpeedSq (T : MONDTheory) (G : GravitationalConstant)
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

/-- At the transition radius the circular speed already obeys the baryonic Tully–Fisher
relation `v⁴ = G M a₀`. -/
lemma MONDTheory.transition_circularSpeedSq_fourth (T : MONDTheory)
    (G : GravitationalConstant) (M : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 < M) :
    (circularSpeedSq (newtonianAcceleration G M (T.transitionRadius G M))
        (T.transitionRadius G M)) ^ 2 = (G : ℝ) * M * T.a0.val := by
  rw [T.transition_circularSpeedSq G M ha0 hM]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg (le_of_lt G.pos) hM.le) ha0.le)

end MOND

end GeneralRelativity.Modified
