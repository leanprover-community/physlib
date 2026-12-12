/-
Copyright (c) 2026 Nicola Bernini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicola Bernini
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring

/-!
# Single-gradient cancellation in a squeezed triangle

The two short momenta are parametrized symmetrically around half the negative long momentum.

## i. Overview

Write the short legs as `p - q/2` and `-p - q/2`, where `q` is the long-mode momentum.
A gradient on the long mode supplies a contraction with `q`. When the two
short-leg contributions are paired, only the difference of their weights can
multiply the term linear in `q`. A linear bound on that difference and a
bounded weight average give a quadratic bound for the paired contraction.

The weight estimates are hypotheses, not consequences of the cubic action
proved here. This does not formalize the full consistency relation.

## ii. Key results

* `pairedLongGradient_eq`: exact decomposition into the weight difference and average.
* `abs_pairedLongGradient_le`: quadratic bound for the paired scalar contribution.

* `pairedLongGradient_swap`: relabeling the two short legs preserves the paired term.

## iii. Table of contents

- A. Paired contraction

## iv. References

* P. Creminelli, G. D'Amico, M. Musso and J. Noreña,
  *The (not so) squeezed limit of the primordial 3-point function*,
  §2.3, point 2. [ref: CreminelliDAll2011Squeezed]
-/

@[expose] public section

namespace Cosmology.SqueezedLimit

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A. Paired contraction -/

/-- Pair the contractions of the long momentum with the two short legs, with
weights `aPlus` and `aMinus` respectively. The three momenta sum to zero. -/
noncomputable def pairedLongGradient (q p : E) (aPlus aMinus : ℝ) : ℝ :=
  aPlus * ⟪q, p - (1 / 2 : ℝ) • q⟫_ℝ + aMinus * ⟪q, -p - (1 / 2 : ℝ) • q⟫_ℝ

/-- Only the difference of the weights multiplies the linear contraction. -/
lemma pairedLongGradient_eq (q p : E) (aPlus aMinus : ℝ) :
    pairedLongGradient q p aPlus aMinus =
      (aPlus - aMinus) * ⟪q, p⟫_ℝ - ((aPlus + aMinus) / 2) * ‖q‖ ^ 2 := by
  simp only [pairedLongGradient, inner_sub_right, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- If the weights differ by at most `L * ‖q‖` and their average has absolute
value at most `M`, the paired contraction is bounded by a multiple of
`‖q‖²`. For fixed `p`, uniform local constants give quadratic suppression
of this term, not of the unnormalized bispectrum. -/
lemma abs_pairedLongGradient_le (q p : E) (aPlus aMinus L M : ℝ) (hL : 0 ≤ L)
    (hdiff : |aPlus - aMinus| ≤ L * ‖q‖) (havg : |(aPlus + aMinus) / 2| ≤ M) :
    |pairedLongGradient q p aPlus aMinus| ≤ (L * ‖p‖ + M) * ‖q‖ ^ 2 := by
  rw [pairedLongGradient_eq]
  calc
    _ ≤ |(aPlus - aMinus) * ⟪q, p⟫_ℝ| + |((aPlus + aMinus) / 2) * ‖q‖ ^ 2| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((aPlus - aMinus) * ⟪q, p⟫_ℝ) (0 : ℝ)
        (((aPlus + aMinus) / 2) * ‖q‖ ^ 2)
    _ = |aPlus - aMinus| * |⟪q, p⟫_ℝ| + |(aPlus + aMinus) / 2| * ‖q‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖q‖)]
    _ ≤ (L * ‖q‖) * (‖q‖ * ‖p‖) + M * ‖q‖ ^ 2 :=
      add_le_add
        (mul_le_mul hdiff (abs_real_inner_le_norm q p) (abs_nonneg _)
          (mul_nonneg hL (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right havg (sq_nonneg _))
    _ = _ := by ring

/-- Exchanging the short legs negates the short reference momentum and swaps
their weights, without changing the paired scalar contribution. -/
lemma pairedLongGradient_swap (q p : E) (aPlus aMinus : ℝ) :
    pairedLongGradient q (-p) aMinus aPlus = pairedLongGradient q p aPlus aMinus := by
  rw [pairedLongGradient_eq, pairedLongGradient_eq, inner_neg_right]
  ring

/-- Equal weights give exactly the quadratic term, including its sign. -/
lemma pairedLongGradient_equal_weights (q p : E) (a : ℝ) :
    pairedLongGradient q p a a = -a * ‖q‖ ^ 2 := by
  rw [pairedLongGradient_eq]
  ring

end Cosmology.SqueezedLimit
