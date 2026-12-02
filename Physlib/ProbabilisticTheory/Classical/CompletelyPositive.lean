/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Basic
public import Physlib.ProbabilisticTheory.CStarAlgebra.CompletelyPositive

/-!
# Channels into classical systems are completely positive

A channel into a classical system stays a channel when the source is coupled to an ancilla.

## i. Overview

Complete positivity is the requirement that a channel acting on part of a larger system still
sends states to states. For a channel into a classical system it is automatic. The observables of
a classical system commute, and every positive map into a commutative C⋆-algebra is completely
positive. This covers channels from a quantum system into a classical system, such as measurements,
and channels between classical systems.

## ii. Key results

- `ProbabilisticTheory.Classical.isCompletelyPositive` : every channel into a classical system is
  completely positive.

## iii. Table of contents

- A. Channels into classical systems

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open scoped ENNReal

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  {X : Type*} {S : StarSubalgebra ℂ (lp (fun _ : X ↦ ℂ) ∞)}
  [IsClosed (S : Set (lp (fun _ : X ↦ ℂ) ∞))]

/-! ## A. Channels into classical systems -/

/-- Every channel into a classical system is completely positive. -/
lemma isCompletelyPositive (Φ : Channel (ofCStarAlgebra 𝒜) (classical S)) :
    Channel.IsCompletelyPositive Φ :=
  Channel.isCompletelyPositive_of_commCStarAlgebra Φ

end ProbabilisticTheory.Classical
