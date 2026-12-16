/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic

/-!

# The standard MOND interpolating function

The standard interpolating function `μ(x) = x / √(1 + x²)` shared by the MOND branches.

## i. Overview

The standard interpolating function interpolates between the deep-MOND regime `μ(x) ~ x` at small
acceleration and the Newtonian regime `μ(x) → 1` at large acceleration. Keeping the definition in
one place lets the MOND phenomenology and the MOND field theory use the same function and prove
their separate limiting and bound properties against it.

## ii. Key results

- `standardMu` : the standard interpolating function `μ(x) = x / √(1 + x²)`.

## iii. Table of contents

- A. Definition

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. Definition

The standard interpolating function is the rational-square-root profile used in the MOND
phenomenology and in the AQUAL field equation.

-/

/-- The standard MOND interpolating function `μ(x) = x / √(1 + x²)`. -/
noncomputable def standardMu (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

end Common

end Modified

end GeneralRelativity
