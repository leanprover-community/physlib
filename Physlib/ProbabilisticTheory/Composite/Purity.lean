/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Extreme
public import Physlib.ProbabilisticTheory.Composite.Uncorrelated

/-!
# Purity in composite systems

A system in a pure state is uncorrelated with every other system.

## i. Overview

A system in a pure state has no correlations with any other system. Correlated systems therefore
have mixed marginals. This holds for entangled quantum systems even if their joint state is pure.

## ii. Key results

- `ProbabilisticTheory.Composite.isUncorrelated_of_isPure_left` : a first system in a pure state is
  uncorrelated with the second system.
- `ProbabilisticTheory.Composite.isUncorrelated_of_isPure_right` : a second system in a pure state
  is uncorrelated with the first system.

## iii. Table of contents

- A. Systems in a pure state

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Composite

variable {P Q R : ProbabilisticTheory} {C : Composite P Q R} {ω : R.State}

/-! ## A. Systems in a pure state -/

/-- A first system in a pure state is uncorrelated with the second system. -/
lemma isUncorrelated_of_isPure_left (h : (C.marginalLeft ω).IsPure) : C.IsUncorrelated ω := by
  intro a b
  obtain ⟨n, hl, hu⟩ := exists_two_sided_bound (b - C.marginalRight ω b • 1)
  have hD := Channel.perturbation_eq_zero_of_isExtreme_of_le_nsmul h
    (ω.toLinearMap ∘ₗ C.prod.flip (b - C.marginalRight ω b • 1)) n (by simp) ?_ ?_
  · simpa [sub_eq_zero, mul_comm] using LinearMap.congr_fun hD a
  · intro a ha
    simpa using map_nonneg ω (C.prod_nonneg ha (neg_le_iff_add_nonneg'.mp hl))
  · intro a ha
    simpa using map_nonneg ω (C.prod_nonneg ha (sub_nonneg.mpr hu))

/-- A second system in a pure state is uncorrelated with the first system. -/
lemma isUncorrelated_of_isPure_right (h : (C.marginalRight ω).IsPure) : C.IsUncorrelated ω :=
  (isUncorrelated_of_isPure_left (C := C.swap) h).swap

end ProbabilisticTheory.Composite
