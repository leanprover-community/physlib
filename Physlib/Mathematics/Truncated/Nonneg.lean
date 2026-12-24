/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Nonneg.Basic

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

open Nonneg Subtype

namespace GeneralProbability.Nonneg

variable {E : Type*}

section basic

variable [Zero E] [Sub E] [SemilatticeSup E]

lemma coe_sub (a b : Nonneg E) : (a - b).val = (a.val - b.val) ⊔ 0 := rfl

lemma sub_coe_le_coe_sub (a b : Nonneg E) : a.val - b.val ≤ (a - b).val := le_sup_left

end basic

section commgroup

variable [AddCommGroup E] [SemilatticeSup E] [AddRightMono E]

lemma coe_sub_eq_sub {a b : Nonneg E} (h : b ≤ a) :
    (a - b).val = a.val - b.val := by
  rwa [coe_sub, sup_eq_left, sub_nonneg, coe_le_coe]

lemma coe_sub_eq_zero {a b : Nonneg E} (h : a ≤ b) : (a - b).val = 0 := by
  rwa [coe_sub, sup_eq_right, sub_nonpos, coe_le_coe]

end commgroup

end GeneralProbability.Nonneg
