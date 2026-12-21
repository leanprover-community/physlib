/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Physlib.Meta.TODO.Basic
public import Physlib.QuantumMechanics.Operators.Basic
/-!

# Normal operators

This is currently a stub, intended to house results on normal operators.

## i. Overview

## ii. Key results

## iii. Table of contents

## iv. References

-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →ₗ.[ℂ] H}

lemma isStarNormal_def : IsStarNormal T ↔ T† * T = T * T† := isStarNormal_iff _

TODO "Prove that `IsStarNormal (T : H →ₗ.[ℂ] H)` is equivalent
  to `T.domain = T†.domain` and `‖T x‖ = ‖T† x‖` for all `x ∈ T.domain`."

TODO "Prove basic properties of `IsStarNormal (T : H →ₗ.[ℂ] H)`,
  paralleling those for `IsSelfAdjoint (T : H →ₗ.[ℂ] H)`."

end LinearPMap
