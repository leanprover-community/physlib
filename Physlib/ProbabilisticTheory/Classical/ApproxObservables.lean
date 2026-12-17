/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.SimpleFunc
public import Physlib.ProbabilisticTheory.Classical.Measurable

/-!
# Approximation of classical observables

Rounding the values of a classical observable down to multiples of `2⁻ⁿ` approximates it by
observables with finitely many values.

## i. Overview

The approximations increase with `n` and differ from the observable by at most `2⁻ⁿ`. So every
observable is their supremum and their limit in the norm.

## ii. Key results

- `ProbabilisticTheory.Classical.ofSimpleFunc` : observables with finitely many values.
- `ProbabilisticTheory.Classical.approxObservables` : the observable rounded down to multiples of
  `2⁻ⁿ`.
- `ProbabilisticTheory.Classical.isLUB_approxObservables` : an observable is the supremum of its
  approximations.
- `ProbabilisticTheory.Classical.tendsto_approxObservables` : an observable is the limit of its
  approximations.

## iii. Table of contents

- A. Observables with finitely many values
- B. Dyadic approximations

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X]

/-! ## A. Observables with finitely many values -/

/-- A function with finitely many values as an observable. -/
noncomputable def ofSimpleFunc : SimpleFunc X ℝ →ₗ[ℝ] Observables (measurable X) where
  toFun g := ofFun g g.measurable (g.map abs).exists_forall_le
  map_add' _ _ := DFunLike.ext _ _ (by intro x; rw [add_apply]; rfl)
  map_smul' _ _ := DFunLike.ext _ _ (by intro x; rw [smul_apply]; rfl)

@[simp]
lemma coe_ofSimpleFunc (g : SimpleFunc X ℝ) : ⇑(ofSimpleFunc g) = g := rfl

/-! ## B. Dyadic approximations -/

/-- The observable rounded down to multiples of `2⁻ⁿ`. -/
noncomputable def approxObservables (f : Observables (measurable X)) (n : ℕ) :
    Observables (measurable X) :=
  ofSimpleFunc (SimpleFunc.dyadicApprox f (measurable_coe f) (exists_abs_le f) n)

lemma monotone_approxObservables (f : Observables (measurable X)) :
    Monotone (approxObservables f) := by
  intro m n h
  exact le_def.mpr (SimpleFunc.monotone_dyadicApprox (measurable_coe f) (exists_abs_le f) h)

/-- The approximation differs from the observable by at most `2⁻ⁿ`. -/
lemma norm_sub_approxObservables_le (f : Observables (measurable X)) (n : ℕ) :
    ‖f - approxObservables f n‖ ≤ (2 ^ n)⁻¹ := by
  refine (norm_le_iff (by positivity)).mpr ?_
  intro x
  rw [sub_apply, approxObservables, coe_ofSimpleFunc, SimpleFunc.sub_dyadicApprox,
    abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
  exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le

/-- An observable is the limit of its approximations. -/
lemma tendsto_approxObservables (f : Observables (measurable X)) :
    Tendsto (approxObservables f) atTop (𝓝 f) := by
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm ?_
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
  intro n
  rw [norm_sub_rev]
  exact norm_sub_approxObservables_le f n

/-- An observable is the supremum of its approximations. -/
lemma isLUB_approxObservables (f : Observables (measurable X)) :
    IsLUB (Set.range (approxObservables f)) f := by
  apply isLUB_range_of_apply
  intro x
  refine isLUB_of_tendsto_atTop ?_ ?_
  · intro m n h
    exact le_def.mp (monotone_approxObservables f h) x
  · refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm ?_
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
    intro n
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (norm_le_iff (by positivity)).mp (norm_sub_approxObservables_le f n) x

/-- Every observable is a limit of observables with finitely many values. -/
lemma denseRange_ofSimpleFunc : DenseRange (ofSimpleFunc (X := X)) := by
  intro f
  exact mem_closure_of_tendsto (tendsto_approxObservables f) (Eventually.of_forall
    (by intro n; exact Set.mem_range_self _))

end ProbabilisticTheory.Classical
