/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.State

/-!
# Centered observables

An observable minus its mean in a state.

## i. Overview

A state `ω` gives each observable `a` its mean `ω a`. The centered observable `a - ω a` describes
the fluctuation of `a` around this mean and has mean zero. Central moments, covariances and
uncertainty relations are built from centered observables.

## ii. Key results

- `ProbabilisticTheory.State.centered` : an observable minus its mean.
- `ProbabilisticTheory.State.commutatorObservable_centered` : centering does not change the
  commutator observable.

## iii. Table of contents

- A. Centered observables

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.State

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. Centered observables -/

/-- The observable `a` minus its mean in the state `ω`. -/
noncomputable def centered (ω : (ofCStarAlgebra 𝒜).State) (a : selfAdjoint 𝒜) : selfAdjoint 𝒜 :=
  a - ω a • 1

/-- A centered observable has mean zero. -/
@[simp]
lemma apply_centered (ω : (ofCStarAlgebra 𝒜).State) (a : selfAdjoint 𝒜) : ω (ω.centered a) = 0 := by
  simp [centered]

/-- The centered observable as an operator. -/
lemma coe_centered (ω : (ofCStarAlgebra 𝒜).State) (a : selfAdjoint 𝒜) :
    (ω.centered a : 𝒜) = a - (ω a : ℂ) • 1 := by
  simp [centered, Complex.coe_smul]

/-- Centering does not change the commutator observable. -/
lemma commutatorObservable_centered (ω : (ofCStarAlgebra 𝒜).State) (a b : selfAdjoint 𝒜) :
    commutatorObservable (ω.centered a) (ω.centered b) = commutatorObservable a b := by
  ext
  simp only [coe_commutatorObservable, coe_centered, Ring.lie_def, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end ProbabilisticTheory.State
