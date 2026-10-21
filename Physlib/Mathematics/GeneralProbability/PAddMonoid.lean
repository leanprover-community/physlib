/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.IsBotOne

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

class PAddMonoid (M : Type*) extends AddZeroClass M where
  perp : M → M → Prop
  zero_perp : ∀ a, perp 0 a
  perp_zero : ∀ a, perp a 0
  perp_assoc_left : ∀ {a b c}, perp a b → perp (a + b) c → perp b c
  perp_assoc_right : ∀ {a b c}, perp a b → perp (a + b) c → perp a (b + c)
  add_assoc : ∀ {a b c}, perp a b → perp (a + b) c → (a + b) + c = a + (b + c)

namespace PAddMonoid

scoped infixl:65 " ⟂ " => perp

variable {M : Type*} [PAddMonoid M]

lemma perp_of_perp_of_add_perp {a b c : M} (hab : a ⟂ b) (habc : (a + b) ⟂ c) : b ⟂ c :=
  perp_assoc_left hab habc

lemma perp_add_of_perp_of_add_perp {a b c : M} (hab : a ⟂ b) (habc : (a + b) ⟂ c) : a ⟂ (b + c) :=
  perp_assoc_right hab habc

instance : Preorder M where
  le a b := ∃ c : M, a ⟂ c ∧ a + c = b
  le_refl a := ⟨0, perp_zero a, add_zero a⟩
  le_trans a b c := by
    rintro ⟨d, perp_d, add_d⟩ ⟨e, perp_e, add_e⟩
    refine ⟨d + e, perp_add_of_perp_of_add_perp perp_d (add_d ▸ perp_e), ?_⟩
    rw [← add_assoc perp_d (add_d ▸ perp_e), add_d, add_e]

lemma le_iff {a b : M} : a ≤ b ↔ ∃ c, a ⟂ c ∧ a + c = b := Iff.rfl

instance : IsBotZeroClass M where
  isBot_zero a := ⟨a, zero_perp a, zero_add a⟩

end PAddMonoid

open PAddMonoid

class PAddCommMonoid (M : Type*) extends PAddMonoid M where
  perp_comm : ∀ {a b : M}, a ⟂ b → b ⟂ a
  add_comm : ∀ {a b : M}, a ⟂ b → a + b = b + a

namespace PAddCommMonoid

variable {M : Type*} [PAddCommMonoid M]

lemma perp_comm_iff {a b : M} : a ⟂ b ↔ b ⟂ a := by
  constructor <;> exact perp_comm

lemma add_comm' {a b : M} (h : b ⟂ a) : a + b = b + a := (add_comm h).symm

lemma perp_of_perp_of_perp_add {a b c : M} (hbc : b ⟂ c) (habc : a ⟂ (b + c)) : a ⟂ b := by
  rw [perp_comm_iff] at *
  exact perp_of_perp_of_add_perp hbc (add_comm hbc ▸ habc)

lemma add_perp_of_perp_perp_add {a b c : M} (hbc : b ⟂ c) (habc : a ⟂ (b + c)) : (a + b) ⟂ c := by
  rw [add_comm (perp_of_perp_of_perp_add hbc habc)]
  rw [perp_comm_iff] at *
  exact perp_add_of_perp_of_add_perp hbc (add_comm hbc ▸ habc)

lemma le_iff' {a b : M} : a ≤ b ↔ ∃ c : M, c ⟂ a ∧ c + a = b := by
  constructor <;> (rintro ⟨c, c_perp, c_add⟩; exact ⟨c, perp_comm c_perp, c_add ▸ add_comm' c_perp⟩)

end PAddCommMonoid
