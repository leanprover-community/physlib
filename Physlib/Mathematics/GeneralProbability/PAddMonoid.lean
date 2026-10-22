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

namespace GeneralProbability

class PAddMonoid (M : Type*) extends AddZeroClass M where
  perp : M → M → Prop
  zero_perp' : ∀ a, perp 0 a
  perp_zero' : ∀ a, perp a 0
  perp_assoc_left' : ∀ {a b c}, perp a b → perp (a + b) c → perp b c
  perp_assoc_right' : ∀ {a b c}, perp a b → perp (a + b) c → perp a (b + c)
  add_assoc' : ∀ {a b c}, perp a b → perp (a + b) c → (a + b) + c = a + (b + c)

section PAddMonoid

scoped infixl:65 " ⟂ " => PAddMonoid.perp

variable {M : Type*} [PAddMonoid M]

lemma zero_perp (a : M) : 0 ⟂ a := PAddMonoid.zero_perp' a

lemma perp_zero (a : M) : a ⟂ 0 := PAddMonoid.perp_zero' a

lemma perp_assoc_left {a b c : M} (h₁ : a ⟂ b) (h₂ : (a + b) ⟂ c) : b ⟂ c :=
  PAddMonoid.perp_assoc_left' h₁ h₂

lemma perp_of_add_perp {a b c : M} (hab : a ⟂ b) (habc : (a + b) ⟂ c) : b ⟂ c :=
  perp_assoc_left hab habc

lemma perp_assoc_right {a b c : M} (h₁ : a ⟂ b) (h₂ : (a + b) ⟂ c) : a ⟂ (b + c) :=
  PAddMonoid.perp_assoc_right' h₁ h₂

lemma perp_add_of_add_perp {a b c : M} (hab : a ⟂ b) (habc : (a + b) ⟂ c) : a ⟂ (b + c) :=
  perp_assoc_right hab habc

lemma add_assoc {a b c : M} (h₁ : a ⟂ b) (h₂ : (a + b) ⟂ c) : (a + b) + c = a + (b + c) :=
  PAddMonoid.add_assoc' h₁ h₂

instance : Preorder M where
  le a b := ∃ c : M, a ⟂ c ∧ a + c = b
  le_refl a := ⟨0, perp_zero a, add_zero a⟩
  le_trans a b c := by
    rintro ⟨d, perp_d, add_d⟩ ⟨e, perp_e, add_e⟩
    refine ⟨d + e, perp_add_of_add_perp perp_d (add_d ▸ perp_e), ?_⟩
    rw [← add_assoc perp_d (add_d ▸ perp_e), add_d, add_e]

lemma le_iff {a b : M} : a ≤ b ↔ ∃ c, a ⟂ c ∧ a + c = b := Iff.rfl

/-- A modified version of `le_iff` that adds `a ⟂ c` as a hypothesis when showing `a + c = b`. -/
lemma le_iff' {a b : M} : a ≤ b ↔ ∃ c, a ⟂ c ∧ (a ⟂ c → a + c = b) := by
  convert le_iff using 3 with c
  exact and_congr_right (fun h => imp_iff_right h)

instance : IsBotZeroClass M where
  isBot_zero a := ⟨a, zero_perp a, zero_add a⟩

end PAddMonoid

class PAddCommMonoid (M : Type*) extends PAddMonoid M where
  perp_comm' : ∀ {a b : M}, a ⟂ b → b ⟂ a
  add_comm' : ∀ {a b : M}, a ⟂ b → a + b = b + a

section PAddCommMonoid

variable {M : Type*} [PAddCommMonoid M]

lemma perp_comm {a b : M} (h : a ⟂ b) : b ⟂ a := PAddCommMonoid.perp_comm' h

lemma add_comm {a b : M} (h : a ⟂ b) : a + b = b + a := PAddCommMonoid.add_comm' h

lemma perp_comm_iff {a b : M} : a ⟂ b ↔ b ⟂ a := ⟨perp_comm, perp_comm⟩

lemma perp_of_perp_add {a b c : M} (hbc : b ⟂ c) (habc : a ⟂ (b + c)) : a ⟂ b := by
  rw [perp_comm_iff] at *
  exact perp_of_add_perp hbc (add_comm hbc ▸ habc)

lemma add_perp_of_perp_add {a b c : M} (hbc : b ⟂ c) (habc : a ⟂ (b + c)) : (a + b) ⟂ c := by
  rw [add_comm (perp_of_perp_add hbc habc)]
  rw [perp_comm_iff] at *
  exact perp_add_of_add_perp hbc (add_comm hbc ▸ habc)

lemma le_iff_comm {a b : M} : a ≤ b ↔ ∃ c : M, c ⟂ a ∧ c + a = b := by
  convert le_iff using 3 with c
  rw [perp_comm_iff]
  refine and_congr_right (fun h ↦ ?_)
  rw [add_comm h]

/-- A modified version of `le_iff_comm` that adds `c ⟂ a` as a hypothesis when showing `c + a = b`. -/
lemma le_iff_comm' {a b : M} : a ≤ b ↔ ∃ c, c ⟂ a ∧ (c ⟂ a → c + a = b) := by
  convert le_iff_comm using 3 with c
  exact and_congr_right (fun h => imp_iff_right h)

end PAddCommMonoid

end GeneralProbability
