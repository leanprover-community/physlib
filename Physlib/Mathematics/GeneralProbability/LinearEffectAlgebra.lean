/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Physlib.Mathematics.GeneralProbability.ConvexEffectAlgebra
public import Physlib.Mathematics.GeneralProbability.OrderUnitSpace

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

open NNReal

namespace GeneralProbability

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [One E]
  [OrderUnitSpace E]

instance : SMul ℝ≥0 (Set.Icc 0 1 : Set E) := sorry

instance : ConvexEffectAlgebra (Set.Icc 0 1 : Set E) := sorry

end GeneralProbability
