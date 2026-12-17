/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Basic
public import Physlib.ProbabilisticTheory.OrderUnit.Archimedean

/-!
# The norm of the observables of a C⋆-algebra

The order-unit norm of an observable is its norm in the C⋆-algebra.

## i. Overview

An observable `A` with `-r ≤ A ≤ r` has expectation values between `-r` and `r`. The order-unit norm
of `A` is the smallest such `r`. It is equal to the norm of `A` in the C⋆-algebra.

## ii. Key results

- `ProbabilisticTheory.orderUnitNorm_eq_norm` : the order-unit norm is the norm of the C⋆-algebra.
- `ProbabilisticTheory.instCompleteSpaceObservables` : the observables are complete.

## iii. Table of contents

- A. The order-unit norm of an observable
- B. Completeness

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. The order-unit norm of an observable -/

/-- The order-unit norm of an observable is its norm in the C⋆-algebra. -/
lemma orderUnitNorm_eq_norm (A : (ofCStarAlgebra 𝒜).Observables) :
    orderUnitNorm A = ‖(A : 𝒜)‖ := by
  obtain ⟨h₀, h₁, h₂⟩ := orderUnitNorm_mem_orderUnitBounds A
  refine le_antisymm (orderUnitNorm_le ⟨norm_nonneg _, ?_, ?_⟩) ?_
  · simpa [← Subtype.coe_le_coe, Algebra.algebraMap_eq_smul_one] using
      A.2.neg_algebraMap_norm_le_self
  · simpa [← Subtype.coe_le_coe, Algebra.algebraMap_eq_smul_one] using
      A.2.le_algebraMap_norm_self
  · cases subsingleton_or_nontrivial 𝒜
    · simpa [Subsingleton.elim (A : 𝒜) 0] using h₀
    refine (IsSelfAdjoint.norm_le_max_of_le_of_le (Subtype.coe_le_coe.mpr h₁)
      (Subtype.coe_le_coe.mpr h₂) A.2).trans_eq ?_
    simp [norm_smul, abs_of_nonneg h₀]

/-! ## B. Completeness -/

/-- The observables of a C⋆-algebra are complete in the order-unit norm. -/
instance instCompleteSpaceObservables : @CompleteSpace (ofCStarAlgebra 𝒜).Observables
    (orderUnitNormedAddCommGroup (P := ofCStarAlgebra 𝒜)).toUniformSpace := by
  let N := orderUnitNormedAddCommGroup (P := ofCStarAlgebra 𝒜)
  have h : N.toPseudoMetricSpace = (inferInstance : PseudoMetricSpace (selfAdjoint 𝒜)) := by
    ext A B
    exact (@dist_eq_norm _ N.toSeminormedAddCommGroup A B).trans
      ((orderUnitNorm_eq_norm (A - B)).trans (dist_eq_norm (A : 𝒜) B).symm)
  rw [h]
  exact (isClosed_eq continuous_star continuous_id).completeSpace_coe

end ProbabilisticTheory
