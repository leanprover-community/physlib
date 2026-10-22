/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Physlib.Mathematics.GeneralProbability.PAddMonoid
public import Mathlib.Basic.Real.Basic

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

namespace GeneralProbability

class GeneralizedEffectAlgebra (E : Type*) extends PAddCommMonoid E where
  add_cancel_left' : ∀ (a : E) {b c : E}, a ⟂ b → a ⟂ c → a + b = a + c → b = c
  add_cancel_right' : ∀ (a : E) {b c : E}, b ⟂ a → c ⟂ a → b + a = c + a → b = c
  positivity' : ∀ {a b : E}, a ⟂ b → a + b = 0 → (a = 0 ∧ b = 0)

section GeneralizedEffectAlgebra

variable {E : Type*} [GeneralizedEffectAlgebra E]

lemma add_cancel_left (a : E) {b c : E} (h₁ : a ⟂ b) (h₂ : a ⟂ c) (h₃ : a + b = a + c) :
    b = c := GeneralizedEffectAlgebra.add_cancel_left' a h₁ h₂ h₃

lemma add_cancel_right (a : E) {b c : E} (h₁ : b ⟂ a) (h₂ : c ⟂ a) (h₃ : b + a = c + a) :
    b = c := GeneralizedEffectAlgebra.add_cancel_right' a h₁ h₂ h₃

lemma positivity {a b : E} (h₁ : a ⟂ b) (h₂ : a + b = 0) : a = 0 ∧ b = 0 :=
  GeneralizedEffectAlgebra.positivity' h₁ h₂

lemma eq_zero_of_add_eq_zero_left {a b : E} (h₁ : a ⟂ b) (h₂ : a + b = 0) : a = 0 :=
  (positivity h₁ h₂).1

lemma eq_zero_of_add_eq_zero_right {a b : E} (h₁ : a ⟂ b) (h₂ : a + b = 0) : b = 0 :=
  (positivity h₁ h₂).2

instance : PartialOrder E where
  le_antisymm a b := by
    rintro ⟨c, c_perp, c_add⟩ ⟨d, d_perp, d_add⟩
    suffices c = 0 ∧ d = 0 by
      rw [← c_add, this.1, add_zero]
    apply positivity (perp_of_add_perp c_perp (c_add ▸ d_perp))
    apply add_cancel_left _ (perp_add_of_add_perp c_perp (c_add ▸ d_perp)) (perp_zero a)
    rw [← add_assoc c_perp (c_add ▸ d_perp), c_add, d_add, add_zero]

end GeneralizedEffectAlgebra

class EffectAlgebra (E : Type*) extends GeneralizedEffectAlgebra E, Compl E where
  perp_compl' : ∀ (a : E), a ⟂ aᶜ
  compl_perp' : ∀ (a : E), aᶜ ⟂ a
  add_compl' : ∀ (a : E), a + aᶜ = 0ᶜ
  compl_add' : ∀ (a : E), aᶜ + a = 0ᶜ
  zero_of_perp_zero_compl' : ∀ {a : E}, a ⟂ 0ᶜ → a = 0
  zero_of_zero_compl_perp' : ∀ {a : E}, 0ᶜ ⟂ a → a = 0

section EffectAlgebra

variable {E : Type*} [EffectAlgebra E]

lemma perp_compl (a : E) : a ⟂ aᶜ := EffectAlgebra.perp_compl' a

lemma compl_perp (a : E) : aᶜ ⟂ a := EffectAlgebra.compl_perp' a

instance : One E := ⟨0ᶜ⟩

lemma zero_compl : (0 : E)ᶜ = 1 := rfl

lemma add_compl_eq_one (a : E) : a + aᶜ = 1 :=
  zero_compl (E := E) ▸ EffectAlgebra.add_compl' a

lemma compl_add_eq_one (a : E) : aᶜ + a = 1 :=
  zero_compl (E := E) ▸ EffectAlgebra.compl_add' a

lemma zero_of_perp_one (a : E) (h : a ⟂ 1) : a = 0 :=
  EffectAlgebra.zero_of_perp_zero_compl' (zero_compl (E := E) ▸ h)

lemma zero_of_one_perp (a : E) (h : 1 ⟂ a) : a = 0 :=
  EffectAlgebra.zero_of_zero_compl_perp' (zero_compl (E := E) ▸ h)

instance : OrderTop E where
  top := 1
  le_top a := ⟨aᶜ, perp_compl a, add_compl_eq_one a⟩

lemma compl_eq_of_add_right_eq_one {a b : E} (h_perp : a ⟂ b) (h_add : a + b = 1) : aᶜ = b := by
  apply add_cancel_left a (perp_compl a) h_perp
  rw [h_add, add_compl_eq_one]

lemma compl_eq_of_add_left_eq_one {a b : E} (h_perp : b ⟂ a) (h_add : b + a = 1) : aᶜ = b := by
  apply add_cancel_right a (compl_perp a) h_perp
  rw [h_add, compl_add_eq_one]

lemma eq_compl_of_add_right_eq_one {a b : E} (h_perp : a ⟂ b) (h_add : a + b = 1) : a = bᶜ := by
  symm
  apply (compl_eq_of_add_right_eq_one (perp_comm h_perp))
  rw [← add_comm h_perp, h_add]

lemma eq_compl_of_add_left_eq_one {a b : E} (h_perp : b ⟂ a) (h_add : b + a = 1) : a = bᶜ := by
  symm
  apply (compl_eq_of_add_left_eq_one (perp_comm h_perp))
  rw [← add_comm h_perp, h_add]

@[simp]
lemma compl_compl (a : E) : aᶜᶜ = a :=
  compl_eq_of_add_right_eq_one (compl_perp a) (compl_add_eq_one a)

lemma perp_iff_le_compl (a b : E) : a ⟂ b ↔ a ≤ bᶜ := by
  constructor <;> intro h
  · rw [le_iff_comm']
    refine ⟨(a + b)ᶜ, perp_of_perp_add h (compl_perp _), fun h' ↦ ?_⟩
    apply eq_compl_of_add_right_eq_one (add_perp_of_perp_add h (compl_perp _))
    rw [add_assoc h' (add_perp_of_perp_add h (compl_perp _)), compl_add_eq_one]
  · obtain ⟨c, c_perp, c_add⟩ := le_iff_comm.mp h
    exact perp_of_add_perp c_perp (c_add ▸ compl_perp b)

lemma le_iff_perp_compl (a b : E) : a ≤ b ↔ a ⟂ bᶜ := by
  convert (perp_iff_le_compl a bᶜ).symm using 1
  rw [compl_compl]

lemma compl_le_compl {a b : E} (h : a ≤ b) : bᶜ ≤ aᶜ := by
  obtain ⟨c, c_perp, c_add⟩ := h
  rw [le_iff_comm]
  refine ⟨c, ?_, ?_⟩
  · exact perp_of_add_perp c_perp (c_add ▸ perp_compl b)
  · apply eq_compl_of_add_left_eq_one
    · exact (perp_add_of_add_perp c_perp (c_add ▸ perp_compl b))
    · rw [← add_assoc c_perp (c_add ▸ perp_compl b), c_add, add_compl_eq_one]

lemma compl_le_compl_iff {a b : E} : aᶜ ≤ bᶜ ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, fun h ↦ compl_le_compl h⟩
  rw [← compl_compl a, ← compl_compl b]
  exact compl_le_compl h

end EffectAlgebra

class ConvexEffectAlgebra (E : Type*) extends EffectAlgebra E, SMul ℝ E where

section ConvexEffectAlgebra

variable {E : Type*} [ConvexEffectAlgebra E]


end ConvexEffectAlgebra

end GeneralProbability
