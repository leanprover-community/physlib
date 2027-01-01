/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Statistics
public import Physlib.ProbabilisticTheory.Composite.Uncorrelated

/-!
# Covariance of uncorrelated systems

Two systems are uncorrelated exactly when their observables have zero covariance.

## i. Overview

The observables of classical and of quantum systems form a C⋆-algebra. Let the product `a ⊗ b` in
a composite system be the operator product of `a ⊗ 1` and `1 ⊗ b`. The two systems are then
uncorrelated exactly when `a ⊗ 1` and `1 ⊗ b` always have covariance zero.

## ii. Key results

- `ProbabilisticTheory.Composite.covariance_include` : the covariance of observables of two
  systems.
- `ProbabilisticTheory.Composite.isUncorrelated_iff_covariance` : uncorrelated systems are those
  with zero covariance.

## iii. Table of contents

- A. Covariance and correlation

## iv. References

* None.

-/

@[expose] public section

open scoped ComplexOrder

namespace ProbabilisticTheory.Composite

variable {P Q : ProbabilisticTheory} {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] (C : Composite P Q (ofCStarAlgebra 𝒜))

/-! ## A. Covariance and correlation -/

/-- The covariance of `a ⊗ 1` and `1 ⊗ b` is `ω (a ⊗ b) - ω (a ⊗ 1) * ω (1 ⊗ b)`. -/
lemma covariance_include
    (hC : ∀ a b, (C.prod a b : 𝒜) = (C.includeLeft a : 𝒜) * (C.includeRight b : 𝒜))
    (ω : (ofCStarAlgebra 𝒜).State) (a : P.Observables) (b : Q.Observables) :
    ω.covariance (C.includeLeft a) (C.includeRight b) =
      ω (C.prod a b) - C.marginalLeft ω a * C.marginalRight ω b := by
  rw [marginalLeft_apply, marginalRight_apply, ← includeLeft_apply, ← includeRight_apply,
    State.covariance, State.coe_centered, State.coe_centered]
  simp [sub_mul, mul_sub, ← hC, State.extend_apply, -includeLeft_apply, -includeRight_apply]

/-- Two systems are uncorrelated exactly when `a ⊗ 1` and `1 ⊗ b` always have covariance zero. -/
lemma isUncorrelated_iff_covariance
    (hC : ∀ a b, (C.prod a b : 𝒜) = (C.includeLeft a : 𝒜) * (C.includeRight b : 𝒜))
    (ω : (ofCStarAlgebra 𝒜).State) :
    C.IsUncorrelated ω ↔ ∀ a b, ω.covariance (C.includeLeft a) (C.includeRight b) = 0 := by
  simp only [C.covariance_include hC, sub_eq_zero, IsUncorrelated]

end ProbabilisticTheory.Composite
