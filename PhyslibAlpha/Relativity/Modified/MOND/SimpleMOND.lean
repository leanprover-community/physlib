/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.MOND.Basic
public import PhyslibAlpha.Relativity.Modified.MOND.InterpolatingFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The explicit simple-MOND acceleration

The nonnegative acceleration solving the MOND relation for the simple interpolating function.

## i. Overview

For the simple interpolating function `simpleMu`, the MOND relation `μ(a / a₀) a = g_N` reduces
to the quadratic `a² = g_N (a₀ + a)`, whose nonnegative root gives an explicit acceleration.

## ii. Key results

- `MONDTheory.simpleMONDAcceleration` : the explicit nonnegative acceleration.
- `MONDTheory.simpleMONDAcceleration_nonneg`, `MONDTheory.simpleMONDAcceleration_sq`,
  `MONDTheory.simpleMONDAcceleration_relation` : its sign, quadratic identity, and the MOND
  relation it solves.

## iii. Table of contents

- A. Simple-MOND acceleration solution

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* 15, 10 (2012),
  Sec. 6.2 (https://arxiv.org/pdf/1112.3960#page=47). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open GeneralRelativity.Modified.Common

/-!

## A. Simple-MOND acceleration solution

The explicit root `(gN + √(gN ^ 2 + 4 * T.a0.val * gN)) / 2` and verification that it solves
`T.Relation simpleMu`.

-/

/-- The explicit nonnegative acceleration `(gN + √(gN ^ 2 + 4 * T.a0.val * gN)) / 2` solving
`T.Relation simpleMu` for Newtonian acceleration `gN`. -/
noncomputable def MONDTheory.simpleMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  (gN + Real.sqrt (gN ^ 2 + 4 * T.a0.val * gN)) / 2

lemma MONDTheory.simpleMONDAcceleration_eq (T : MONDTheory) (gN : ℝ) :
    T.simpleMONDAcceleration gN = (gN + Real.sqrt (gN ^ 2 + 4 * T.a0.val * gN)) / 2 := rfl

/-- For nonnegative acceleration scale `T.a0.val` and Newtonian acceleration `gN`,
`T.simpleMONDAcceleration gN` is nonnegative. -/
lemma MONDTheory.simpleMONDAcceleration_nonneg (T : MONDTheory) (ha0 : 0 ≤ T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) : 0 ≤ T.simpleMONDAcceleration gN := by
  have hsq : 0 ≤ gN ^ 2 + 4 * T.a0.val * gN := by positivity
  have hroot : 0 ≤ Real.sqrt (gN ^ 2 + 4 * T.a0.val * gN) := Real.sqrt_nonneg _
  rw [MONDTheory.simpleMONDAcceleration_eq]
  linarith

/-- For nonnegative acceleration scale `T.a0.val` and Newtonian acceleration `gN`, the square of
`T.simpleMONDAcceleration gN` equals `gN * T.simpleMONDAcceleration gN + T.a0.val * gN`. -/
lemma MONDTheory.simpleMONDAcceleration_sq (T : MONDTheory) (ha0 : 0 ≤ T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.simpleMONDAcceleration gN ^ 2 =
      gN * T.simpleMONDAcceleration gN + T.a0.val * gN := by
  have hsq : 0 ≤ gN ^ 2 + 4 * T.a0.val * gN := by positivity
  have hroot := Real.sq_sqrt hsq
  rw [MONDTheory.simpleMONDAcceleration_eq]
  nlinarith [hroot]

/-- For positive acceleration scale `T.a0.val` and nonnegative Newtonian acceleration `gN`,
`T.simpleMONDAcceleration gN` satisfies `T.Relation simpleMu`. -/
lemma MONDTheory.simpleMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0.val) {gN : ℝ}
    (hgN : 0 ≤ gN) :
    T.Relation simpleMu (T.simpleMONDAcceleration gN) gN := by
  have hsq := T.simpleMONDAcceleration_sq ha0.le hgN
  have hnonneg := T.simpleMONDAcceleration_nonneg ha0.le hgN
  have hden : T.a0.val + T.simpleMONDAcceleration gN ≠ 0 := by linarith
  rw [MONDTheory.relation_iff, simpleMu_div ha0.ne' hden]
  field_simp [hden]
  rw [hsq]
  ring

end MOND

end GeneralRelativity.Modified
