/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.Mathematics.ForMathlib.ContinuousCompletelyPositiveMap
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.LieProductFormula

/-!

# Complete positivity and the Lie product formula

The exponential of a sum of two generators of completely positive semigroups is completely
positive.

## i. Overview

If `exp (r X)` and `exp (r Y)` are completely positive for every `r ≥ 0`, the Lie product formula
writes `exp (X + Y)` as a limit of powers of `exp (X / n) exp (Y / n)`. These are completely
positive, and completely positive maps form a closed set, so `exp (X + Y)` is completely positive.

## ii. Key results

- `ContinuousLinearMap.isCompletelyPositive_exp_add` : if `exp (r X)` and `exp (r Y)` are
  completely positive for all `r ≥ 0`, so is `exp (X + Y)`.

## iii. Table of contents

- A. The Lie product formula

## iv. References

* None.

-/

@[expose] public section

open scoped ComplexOrder

namespace ContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ## A. The Lie product formula -/

/-- If `exp (r X)` and `exp (r Y)` are completely positive for every `r ≥ 0`, so is
`exp (X + Y)`. -/
lemma isCompletelyPositive_exp_add {X Y : A →L[ℂ] A}
    (hX : ∀ r : ℝ, 0 ≤ r → (NormedSpace.exp ((r : ℂ) • X)).IsCompletelyPositive)
    (hY : ∀ r : ℝ, 0 ≤ r → (NormedSpace.exp ((r : ℂ) • Y)).IsCompletelyPositive) :
    (NormedSpace.exp (X + Y)).IsCompletelyPositive := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro k M hM
    rwa [show M.map _ = M from CStarMatrix.ext fun _ _ => Subsingleton.elim _ _]
  refine isClosed_setOf_isCompletelyPositive.mem_of_tendsto
    (NormedSpace.tendsto_exp_mul_exp_pow X Y) (Filter.Eventually.of_forall fun n => ?_)
  have hr (Z : A →L[ℂ] A) : NormedSpace.exp ((n : ℝ)⁻¹ • Z) =
      NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • Z) := by
    refine congrArg NormedSpace.exp ?_
    ext a
    simp only [smul_apply]
    exact (Complex.coe_smul _ _).symm
  simp only [Set.mem_ofPred_eq, hr]
  exact ((hX _ (by positivity)).mul (hY _ (by positivity))).pow n

end ContinuousLinearMap
