/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Mathlib.Algebra.Order.Group.Lattice
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Basic.NNReal.Defs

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

variable {E : Type*} [AddCommGroup E] [Lattice E] [One E] [ZeroLEOneClass E]

def toIcc (x : E) : Icc (0 : E) 1 := ⟨(x ⊔ 0) ⊓ 1, by simp⟩

lemma coe_toIcc (x : E) : (toIcc x).val = (x ⊔ 0) ⊓ 1 := rfl

scoped instance : Zero (Icc (0 : E) 1) where
  zero := ⟨0, ⟨le_refl 0, zero_le_one⟩⟩

@[simp]
lemma coe_zero : (0 : Icc (0 : E) 1).val = 0 := rfl

scoped instance : One (Icc (0 : E) 1) where
  one := ⟨1, ⟨zero_le_one, le_refl 1⟩⟩

@[simp]
lemma coe_one : (1 : Icc (0 : E) 1).val = 1 := rfl

scoped instance : Add (Icc (0 : E) 1) where
  add a b := Icc.toIcc (a + b : E)

lemma coe_add' (a b : Icc (0 : E) 1) : (a + b).val = ((a.val + b.val) ⊔ 0) ⊓ 1 := rfl

lemma coe_add [AddLeftMono E] (a b : Icc (0 : E) 1) : (a + b).val = (a.val + b.val) ⊓ 1 := by
  rw [coe_add', sup_eq_left.mpr (add_nonneg a.2.1 b.2.1)]

lemma coe_add_le_add_coe [AddLeftMono E] (a b : Icc (0 : E) 1) : (a + b).val ≤ a.val + b.val :=
  coe_add a b ▸ inf_le_left

lemma coe_add_eq_add [AddLeftMono E] {a b : Icc (0 : E) 1} (h : a.val + b.val ≤ 1):
    (a + b).val = a.val + b.val := by
  rwa [coe_add, inf_eq_left]

lemma coe_add_eq_one [AddLeftMono E] {a b : Icc (0 : E) 1} (h : 1 ≤ a.val + b.val) :
    (a + b).val = 1 := by
  rwa [coe_add, inf_eq_right]

lemma add_eq_one_iff_le_coe_add [AddLeftMono E] {a b : Icc (0 : E) 1} :
    a + b = 1 ↔ 1 ≤ a.val + b.val := by
  constructor <;> intro h
  · rwa [← val_inj, coe_one, coe_add, inf_eq_right] at h
  · rw [← val_inj, coe_one]
    exact coe_add_eq_one h

scoped instance [AddLeftMono E] : AddCommMonoid (Icc (0 : E) 1) where
  add_assoc a b c := by
    simp only [← val_inj, coe_add, inf_add, add_inf, add_assoc, inf_eq_inf_iff_right]
    constructor <;> apply inf_le_inf inf_le_left
    · exact ((le_add_iff_nonneg_right (1 : E)).mpr c.2.1)
    · exact ((le_add_iff_nonneg_left (1 : E)).mpr a.2.1)
  zero_add a := by ext; simp [coe_add, a.2.2]
  add_zero a := by ext; simp [coe_add, a.2.2]
  add_comm a b := by ext; rw [coe_add', coe_add', add_comm]
  nsmul := nsmulRec

scoped instance : Sub (Icc (0 : E) 1) where
  sub a b := Icc.toIcc (a - b : E)

lemma coe_sub' (a b : Icc (0 : E) 1) : (a - b).val = ((a.val - b.val) ⊔ 0) ⊓ 1 := rfl

lemma coe_sub [AddLeftMono E] (a b : Icc (0 : E) 1) : (a - b).val = (a.val - b.val) ⊔ 0 := by
  simpa [coe_sub'] using le_trans a.2.2 (le_add_of_nonneg_right b.2.1)

lemma sub_coe_le_coe_sub [AddLeftMono E] (a b : Icc (0 : E) 1) : a.val - b.val ≤ (a - b).val :=
  coe_sub a b ▸ le_sup_left

lemma coe_sub_eq_zero [AddLeftMono E] {a b : Icc (0 : E) 1} (h : a ≤ b) : (a - b).val = 0 := by
  rwa [coe_sub, sup_eq_right, sub_nonpos, coe_le_coe]

lemma coe_sub_eq_sub [AddLeftMono E] {a b : Icc (0 : E) 1} (h : b ≤ a) :
    (a - b).val = a.val - b.val := by
  rwa [coe_sub, sup_eq_left, sub_nonneg, coe_le_coe]

lemma coe_one_sub [AddLeftMono E] {a : Icc (0 : E) 1} : (1 - a).val = 1 - a.val :=
  coe_sub_eq_sub a.2.2

open NNReal

variable [Module ℝ≥0 E]

scoped instance : SMul ℝ≥0 (Icc (0 : E) 1) where
  smul t a := toIcc (t • a.val)

lemma smul_apply (t : ℝ≥0) (a : Icc (0 : E) 1) : t • a = toIcc (t • a.val) := rfl

lemma coe_smul [IsOrderedModule ℝ≥0 E] (t : ℝ≥0) (a : Icc (0 : E) 1) : (t • a).val = t • a.val ⊓ 1 := by
  rw [smul_apply, coe_toIcc, sup_eq_left.mpr (smul_nonneg zero_le a.2.1)]

scoped instance [AddLeftMono E] [IsOrderedModule ℝ≥0 E] : Module ℝ≥0 (Icc (0 : E) 1) where
  smul t a := toIcc (t • a.val)
  mul_smul s t a := by sorry
  one_smul := by sorry
  smul_zero := by sorry
  smul_add := by sorry
  add_smul := by sorry
  zero_smul := by sorry

end GeneralProbability.Icc
