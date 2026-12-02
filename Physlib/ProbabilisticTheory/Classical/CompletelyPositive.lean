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

The observables of a classical system commute. Positivity on individual observables then
implies positivity at every matrix size for channels with a classical source or target.

## ii. Key results

- `ProbabilisticTheory.Classical.isCompletelyPositive` : every channel into a classical system is
  completely positive.
- `ProbabilisticTheory.Classical.isCompletelyPositive_source` : every channel from a classical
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
lemma isCompletelyPositive (Φ : Channel (ofCStarAlgebra 𝒜) (classical S)) :
    Channel.IsCompletelyPositive Φ :=
  Channel.isCompletelyPositive_of_commCStarAlgebra Φ

/-- Every channel from a classical system is completely positive. -/
lemma isCompletelyPositive_source (Φ : Channel (classical S) (ofCStarAlgebra 𝒜)) :
    Channel.IsCompletelyPositive Φ :=
  Channel.isCompletelyPositive_of_commutative_source Φ

end ProbabilisticTheory.Classical
