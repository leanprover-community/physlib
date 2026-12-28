/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Common.StandardMuAcceleration
public import PhyslibAlpha.Relativity.Modified.MOND.Basic

/-!

# The explicit standard-MOND acceleration

The nonnegative acceleration solving the MOND relation for the standard interpolating function.

## i. Overview

For the standard interpolating function `standardMu (x) = x / √(1 + x²)`, the MOND relation
`μ(a / a₀) a = g_N` reduces to the quartic `a⁴ = g_N² (a₀² + a²)`, whose nonnegative root is
`a = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`.

## ii. Key results

- `MONDTheory.standardMONDAcceleration` : the explicit nonnegative acceleration.
- `MONDTheory.standardMONDAcceleration_nonneg`, `MONDTheory.standardMONDAcceleration_pos`,
  `MONDTheory.le_standardMONDAcceleration` : its sign and Newtonian lower bound.
- `MONDTheory.standardMONDAcceleration_relation` : the MOND relation it solves.
- `MONDTheory.circularSpeedSq_standardMONDAcceleration_mul_standardMu` : its rotation-curve
  relation.

## iii. Table of contents

- A. Standard-MOND acceleration solution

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

## A. Standard-MOND acceleration solution

The `MONDTheory` wrapper around `standardMuAcceleration`, its positivity and Newtonian lower
bound, and the resulting circular-speed relation.

-/

/-- The explicit nonnegative acceleration solving `T.Relation standardMu` for Newtonian
acceleration `gN`. -/
noncomputable def MONDTheory.standardMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  standardMuAcceleration T.a0.val gN

/-- For any Newtonian acceleration `gN`, `T.standardMONDAcceleration gN` is nonnegative. -/
lemma MONDTheory.standardMONDAcceleration_nonneg (T : MONDTheory) (gN : ℝ) :
    0 ≤ T.standardMONDAcceleration gN :=
  standardMuAcceleration_nonneg T.a0.val gN

/-- For positive acceleration scale `T.a0.val` and positive Newtonian acceleration `gN`,
`T.standardMONDAcceleration gN` is positive. -/
lemma MONDTheory.standardMONDAcceleration_pos (T : MONDTheory) (ha0 : 0 < T.a0.val)
    {gN : ℝ} (hgN : 0 < gN) : 0 < T.standardMONDAcceleration gN :=
  standardMuAcceleration_pos ha0 hgN

/-- For positive acceleration scale `T.a0.val` and nonnegative Newtonian acceleration `gN`,
`T.standardMONDAcceleration gN` is at least `gN`. -/
lemma MONDTheory.le_standardMONDAcceleration (T : MONDTheory) (ha0 : 0 < T.a0.val)
    {gN : ℝ} (hgN : 0 ≤ gN) : gN ≤ T.standardMONDAcceleration gN :=
  le_standardMuAcceleration ha0 hgN

/-- For positive acceleration scale `T.a0.val` and nonnegative Newtonian acceleration `gN`,
`T.standardMONDAcceleration gN` satisfies `T.Relation standardMu`. -/
lemma MONDTheory.standardMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0.val)
    {gN : ℝ} (hgN : 0 ≤ gN) :
    T.Relation standardMu (T.standardMONDAcceleration gN) gN :=
  standardMuAcceleration_relation ha0 hgN

/-- For a nonnegative mass `M` and nonzero radius `r`, the standard-MOND squared circular speed
multiplied by `standardMu` evaluated at the acceleration ratio equals `G.val * M / r`. -/
lemma MONDTheory.circularSpeedSq_standardMONDAcceleration_mul_standardMu (T : MONDTheory)
    (G : GravitationalConstant) (M r : ℝ) (ha0 : 0 < T.a0.val) (hM : 0 ≤ M) (hr : r ≠ 0) :
    circularSpeedSq (T.standardMONDAcceleration (newtonianAcceleration G M r)) r *
        standardMu (T.standardMONDAcceleration (newtonianAcceleration G M r) / T.a0.val) =
      (G : ℝ) * M / r :=
  T.circularSpeedSq_mul_mu G M r _ standardMu hr
    (T.standardMONDAcceleration_relation ha0 (newtonianAcceleration_nonneg G hM r))

end MOND

end GeneralRelativity.Modified
