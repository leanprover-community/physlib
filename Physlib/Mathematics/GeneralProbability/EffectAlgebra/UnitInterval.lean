/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Physlib.Mathematics.Truncated.UnitInterval
public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Convex

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

open Subtype Set

namespace GeneralProbability.Icc

variable {E : Type*} [AddCommGroup E] [Lattice E] [One E] [ZeroLEOneClass E] [IsOrderedAddMonoid E]

scoped instance : GeneralizedEffectAlgebra (Icc (0 : E) 1) where
  isBot_zero a := a.2.1
  tsub_le_iff_right a b c := by simp [← Subtype.coe_le_coe, Icc.coe_add, Icc.coe_sub, c.2.1, a.2.2]
  tsub_add_le_of_le h := by
    simp [← Subtype.coe_le_coe, Icc.coe_add, Icc.coe_sub_eq_sub h, sub_add_cancel]

scoped instance : EffectAlgebra (Icc (0 : E) 1) where
  isTop_one a := a.2.2
  le_add_tsub_of_le_tsub {a b} h := by
    rw [← coe_le_coe, coe_sub_eq_sub b.2.2, le_sub_iff_add_le, add_comm] at h
    rw [← coe_le_coe, coe_sub_eq_sub (self_le_add_left a b), coe_add_eq_add h]
    exact le_add_tsub'

end GeneralProbability.Icc
