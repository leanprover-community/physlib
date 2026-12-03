/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Basic
public import Physlib.ProbabilisticTheory.CStarAlgebra.CompletelyPositive

/-!
# Complete positivity of classical channels

A channel with a classical source or target is completely positive.

## i. Overview

The observables of a classical system form a commutative C⋆-algebra. A positive map into or out of
a commutative C⋆-algebra is completely positive. So every channel into or out of a classical system
is completely positive.

## ii. Key results

- `ProbabilisticTheory.Classical.isCompletelyPositive_of_target` : every channel into a classical
  system is completely positive.
- `ProbabilisticTheory.Classical.isCompletelyPositive_of_source` : every channel out of a classical
  system is completely positive.

## iii. Table of contents

- A. Channels with a classical source or target

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open scoped ENNReal

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {X : Type*} {S : StarSubalgebra ℂ (lp (fun _ : X ↦ ℂ) ∞)}
  [IsClosed (S : Set (lp (fun _ : X ↦ ℂ) ∞))]

/-! ## A. Channels with a classical source or target -/

/-- Every channel into a classical system is completely positive. -/
lemma isCompletelyPositive_of_target (Φ : Channel (ofCStarAlgebra 𝒜) (classical S)) :
    Channel.IsCompletelyPositive Φ :=
  Channel.isCompletelyPositive_of_commutative_target Φ

/-- Every channel out of a classical system is completely positive. -/
lemma isCompletelyPositive_of_source (Φ : Channel (classical S) (ofCStarAlgebra 𝒜)) :
    Channel.IsCompletelyPositive Φ :=
  Channel.isCompletelyPositive_of_commutative_source Φ

end ProbabilisticTheory.Classical
