/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The two-sided norm-order bridge for self-adjoint elements

Mathlib's `CStarAlgebra.norm_le_iff_le_algebraMap` characterises the norm of a *nonnegative*
element by a one-sided order bound: `‖a‖ ≤ r ↔ a ≤ algebraMap ℝ A r`.  The self-adjoint
analogue is the two-sided bound

  `x ∈ Set.Icc (algebraMap ℝ A (-r)) (algebraMap ℝ A r) ↔ ‖x‖ ≤ r`,

which is not in mathlib.  It is the estimate that converts an operator sandwich
`-r • 1 ≤ x ≤ r • 1` into a norm bound and is the last step of every Riemann--Stieltjes
reconstruction argument for the spectral theorem: the tagged sums approximate the operator in
*order* and this lemma converts the order approximation into a *norm* approximation.

It converts an operator sandwich into a norm bound, as needed at the end of a
Riemann–Stieltjes reconstruction argument.

## Main results

* `IsSelfAdjoint.mem_Icc_algebraMap_iff_norm_le`: for self-adjoint `x` in a nontrivial unital
  C⋆-algebra, `algebraMap ℝ A (-r) ≤ x ≤ algebraMap ℝ A r ↔ ‖x‖ ≤ r`.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean`, with the author's permission.
-/

@[expose] public section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The two-sided norm-order bridge: a self-adjoint element has norm at most `r` exactly
when it lies between `-r` and `r` (as multiples of the identity).  The self-adjoint companion
of `CStarAlgebra.norm_le_iff_le_algebraMap`. -/
theorem IsSelfAdjoint.mem_Icc_algebraMap_iff_norm_le [Nontrivial A] {x : A} {r : ℝ}
    (hx : IsSelfAdjoint x) :
    x ∈ Set.Icc (algebraMap ℝ A (-r)) (algebraMap ℝ A r) ↔ ‖x‖ ≤ r := by
  constructor
  · rintro ⟨hlow, hup⟩
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum x hx with h | h
    · exact (le_algebraMap_iff_spectrum_le hx).mp hup _ h
    · have := (algebraMap_le_iff_le_spectrum hx).mp hlow _ h
      linarith
  · intro h
    have h1 : x ≤ algebraMap ℝ A r :=
      hx.le_algebraMap_norm_self.trans (by
        rw [← sub_nonneg, ← map_sub]
        exact algebraMap_nonneg A (by linarith))
    have h2 : algebraMap ℝ A (-r) ≤ x := by
      have hneg : -x ≤ algebraMap ℝ A r :=
        hx.neg.le_algebraMap_norm_self.trans (by
          rw [← sub_nonneg, ← map_sub]
          exact algebraMap_nonneg A (by rw [norm_neg]; linarith))
      rw [map_neg]
      exact neg_le.mp hneg
    exact ⟨h2, h1⟩
