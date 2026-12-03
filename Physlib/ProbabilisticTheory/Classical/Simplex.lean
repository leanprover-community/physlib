/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.NormalState

/-!
# The normal states of a finite classical system form a simplex

Every normal state of a finite classical system is a convex sum of Dirac states in exactly one way.

## i. Overview

A probability vector `t` assigns each configuration `x` a weight `tₓ ≥ 0` with `∑ₓ tₓ = 1`. On a
finite configuration space it gives the normal state `∑ₓ tₓ δₓ`. Every normal state arises from
exactly one probability vector. The normal states thus form a simplex whose vertices are the Dirac
states.

## ii. Key results

- `ProbabilisticTheory.Classical.probabilityVectorEquiv` : on a finite configuration space the
  probability vectors are the probability distributions.
- `ProbabilisticTheory.Classical.simplexEquiv` : every normal state is the convex sum `∑ₓ tₓ δₓ`
  of Dirac states for exactly one probability vector `t`.

## iii. Table of contents

- A. Probability vectors are probability distributions
- B. The normal states form a simplex

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-! ## A. Probability vectors are probability distributions -/

/-- A probability vector assigns each configuration `x` a weight `tₓ ≥ 0` with `∑ₓ tₓ = 1`. On a
finite configuration space it is the probability distribution `∑ₓ tₓ δₓ`. -/
noncomputable def probabilityVectorEquiv : Convexity.StdSimplex ℝ X ≃ ProbabilityMeasure X where
  toFun t := ⟨∑ x, ENNReal.ofReal (t.weights x) • Measure.dirac x,
    ⟨by simp [← ENNReal.ofReal_sum_of_nonneg]⟩⟩
  invFun μ :=
    { weights := Finsupp.equivFunOnFinite.symm fun x ↦ (μ : Measure X).real {x}
      nonneg := by
        intro x
        simp
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simpa using sum_measureReal_singleton (μ := (μ : Measure X)) Finset.univ }
  left_inv t := by
    ext x
    change (∑ y, ENNReal.ofReal (t.weights y) • Measure.dirac y : Measure X).real {x} = t.weights x
    rw [← Measure.sum_fintype, measureReal_def, Measure.sum_smul_dirac_singleton,
      ENNReal.toReal_ofReal (t.weights_nonneg x)]
  right_inv μ := by
    apply ProbabilityMeasure.toMeasure_injective
    conv_rhs => rw [← Measure.sum_smul_dirac (μ : Measure X), Measure.sum_fintype]
    simp

/-! ## B. The normal states form a simplex -/

/-- Every normal state is the convex sum `∑ₓ tₓ δₓ` of Dirac states for exactly one family of
weights `tₓ ≥ 0` with `∑ₓ tₓ = 1`. The normal states form a simplex whose vertices are the Dirac
states. -/
noncomputable def simplexEquiv :
    Convexity.StdSimplex ℝ X ≃ {ω : State (measurable X) // ω.IsNormal} :=
  probabilityVectorEquiv.trans distributionEquiv.symm

/-- The normal state of a probability vector `t` is the convex sum `∑ₓ tₓ δₓ` of Dirac states. -/
lemma simplexEquiv_apply (t : Convexity.StdSimplex ℝ X) (f : Observables (measurable X)) :
    (simplexEquiv t).1 f = ∑ x, t.weights x * dirac _ x f := by
  change ∫ x, f x ∂(∑ y, ENNReal.ofReal (t.weights y) • Measure.dirac y) = _
  rw [integral_finsetSum_measure]
  · simp [integral_dirac, t.weights_nonneg]
  · intro i _
    exact (integrable f _).smul_measure (by simp)

end ProbabilisticTheory.Classical
