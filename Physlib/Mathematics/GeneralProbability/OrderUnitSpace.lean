/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Daniel Morrison
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!

#

## i. Overview

## ii. Key results

## iii. Table of contents

## iv. References

-/

@[expose] public section

/-- An ordered vector space. -/
class OrderedVectorSpace (R E : Type*) [Semiring R] [Preorder R] [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] extends Module R E, PosSMulMono R E

namespace OrderedVectorSpace

variable {R E : Type*} [Semiring R] [Preorder R] [AddCommGroup E] [PartialOrder E]
  [IsOrderedAddMonoid E] [OrderedVectorSpace R E]

end OrderedVectorSpace

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]

class OrderUnitSpace (E : Type*) [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [One E]
    extends OrderedVectorSpace ℝ E where
  /-- Every element is bounded above by a scalar multiple of the order unit. -/
  exists_le_smul_one : ∀ B : E, ∃ r : ℝ, 0 < r ∧ B ≤ r • 1

namespace OrderUnitSpace

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [One E]
  [OrderUnitSpace E]

instance : PosSMulReflectLE ℝ E where
  le_of_smul_le_smul_left r r_pos a b h := by
    suffices r⁻¹ • r • a ≤ r⁻¹ • r • b by
      rwa [inv_smul_smul₀ r_pos.ne', inv_smul_smul₀ r_pos.ne'] at this
    exact smul_le_smul_of_nonneg_left h (by positivity)

instance : ZeroLEOneClass E where
  zero_le_one := by
    obtain ⟨r, r_pos, hr⟩ := exists_le_smul_one (0 : E)
    rwa [← smul_le_smul_iff_of_pos_left r_pos, smul_zero]

end OrderUnitSpace
