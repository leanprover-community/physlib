/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The continuous functional calculus through inner products

The order on continuous linear endomorphisms gives nonnegative diagonal inner
products for positive operators.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/CfcPositive.lean`, with the author's permission.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A nonnegative operator has nonnegative diagonal inner products.  This is
`ContinuousLinearMap.le_def` read through `inner_re_symm`. -/
theorem re_inner_nonneg_of_nonneg [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ RCLike.re (inner ℂ x (T x)) := by
  rw [ContinuousLinearMap.le_def] at hT
  simpa [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm] using hT.2 x

variable [CompleteSpace H]

end ContinuousLinearMap
