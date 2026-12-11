/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Physlib.Mathematics.Truncated.Nonneg
public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Basic

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

open Subtype

namespace GeneralProbability.Nonneg

variable {E : Type*} [AddCommGroup E] [SemilatticeSup E] [IsOrderedAddMonoid E]

scoped instance : GeneralizedEffectAlgebra (Nonneg E) where
  isBot_zero := Subtype.property
  tsub_le_iff_right a b c := by simp [← coe_le_coe, coe_sub, c.2]
  tsub_add_le_of_le h := by simp [← coe_le_coe, coe_sub_eq_sub h]

end GeneralProbability.Nonneg
