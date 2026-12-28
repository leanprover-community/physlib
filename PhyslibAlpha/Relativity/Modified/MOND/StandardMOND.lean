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

For the shared standard interpolating function `standardMu (x) = x / √(1 + x²)`, the MOND
relation `μ(a / a₀) a = g_N` reduces to the quartic `a⁴ = g_N² (a₀² + a²)`, whose nonnegative
root is `a = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`.

## ii. Key results

- `MONDTheory.standardMONDAcceleration` : the explicit nonnegative acceleration.
- `MONDTheory.standardMONDAcceleration_relation` : the relation it solves.
- `MONDTheory.standardMOND_rotation_curve` : its rotation-curve relation.

## iii. Table of contents

- A. Standard-MOND acceleration solution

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

## A. Standard-MOND acceleration solution

For the shared standard interpolating function `standardMu (x) = x / √(1 + x²)`, the MOND relation
`μ(a / a₀) a = g_N` reduces to the quartic `a⁴ = g_N² (a₀² + a²)`, whose nonnegative root is
`a = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`.

-/

/-- Explicit standard-MOND acceleration solving `standardMu (a / a₀) a = g_N`: the nonnegative
root `√((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. -/
noncomputable def MONDTheory.standardMONDAcceleration (T : MONDTheory) (gN : ℝ) : ℝ :=
  standardMuAcceleration T.a0.val gN

/-- The standard-MOND acceleration satisfies the MOND relation with the shared standard
interpolating function for positive `a₀` and nonnegative Newtonian acceleration. -/
lemma MONDTheory.standardMONDAcceleration_relation (T : MONDTheory) (ha0 : 0 < T.a0.val)
    {gN : ℝ} (hgN : 0 ≤ gN) :
    T.Relation standardMu (T.standardMONDAcceleration gN) gN :=
  standardMuAcceleration_relation ha0 hgN

/-- The standard-MOND circular-speed relation: `v² μ(a / a₀) = G M / r` with
`a = standardMONDAcceleration (newtonianAcceleration G M r)`. -/
lemma MONDTheory.standardMOND_rotation_curve (T : MONDTheory) (G : GravitationalConstant)
    (M r : ℝ) (ha0 : 0 < T.a0.val) (hGM : 0 ≤ (G : ℝ) * M) (hr : r ≠ 0) :
    circularSpeedSq (T.standardMONDAcceleration (newtonianAcceleration G M r)) r *
        standardMu (T.standardMONDAcceleration (newtonianAcceleration G M r) / T.a0.val) =
      (G : ℝ) * M / r := by
  apply T.rotation_curve_relation G M r
  · exact hr
  · simpa only [newtonianAcceleration] using
      T.standardMONDAcceleration_relation ha0 (div_nonneg hGM (sq_nonneg r))

end MOND

end GeneralRelativity.Modified
