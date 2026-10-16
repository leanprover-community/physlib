/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Physlib.Mathematics.GeneralProbability.PAddMonoid

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

open PAddMonoid

class GeneralizedEffectAlgebra (E : Type*) extends PAddCommMonoid E where
  add_cancel_left : ∀ {a b c : E}, a ⟂ b → a ⟂ c → a + b = a + c → b = c
  add_cancel_right : ∀ {a b c : E}, b ⟂ a → c ⟂ a → b + a = c + a → b = c
  positivity : ∀ {a b : E}, a ⟂ b → a + b = 0 → (a = 0 ∧ b = 0)

namespace GeneralizedEffectAlgebra

variable {E : Type*} [GeneralizedEffectAlgebra E]

instance : PartialOrder E where
  le_antisymm a b := by
    rintro ⟨c, c_perp, c_add⟩ ⟨d, d_perp, d_add⟩
    suffices c = 0 ∧ d = 0 by
      rw [← c_add, this.1, add_zero]
    apply positivity (perp_of_perp_of_add_perp c_perp (c_add ▸ d_perp))
    apply add_cancel_left (perp_add_of_perp_of_add_perp c_perp (c_add ▸ d_perp)) (perp_zero a)
    rw [← add_assoc c_perp (c_add ▸ d_perp), c_add, d_add, add_zero]

end GeneralizedEffectAlgebra

class EffectAlgebra (E : Type*) extends GeneralizedEffectAlgebra E, Compl E where
  perp_compl : ∀ (a : E), a ⟂ aᶜ
  compl_perp : ∀ (a : E), aᶜ ⟂ a
  add_compl : ∀ {a : E}, a + aᶜ = 0ᶜ
  compl_add : ∀ {a : E}, aᶜ + a = 0ᶜ
  zero_of_perp_zero_compl : ∀ {a : E}, a ⟂ 0ᶜ → a = 0
  zero_of_zero_compl_perp : ∀ {a : E}, 0ᶜ ⟂ a → a = 0

namespace EffectAlgebra

variable {E : Type*} [EffectAlgebra E]

instance : One E := ⟨0ᶜ⟩

lemma zero_compl : (0 : E)ᶜ = 1 := rfl

lemma add_compl_eq_one (a : E) : a + aᶜ = 1 := zero_compl (E := E) ▸ add_compl

lemma compl_add_eq_one (a : E) : aᶜ + a = 1 := zero_compl (E := E) ▸ compl_add

lemma zero_of_perp_one (a : E) : a ⟂ 1 → a = 0 := zero_compl (E := E) ▸ zero_of_perp_zero_compl

lemma zero_of_one_perp (a : E) : 1 ⟂ a → a = 0 := zero_compl (E := E) ▸ zero_of_zero_compl_perp

instance : OrderTop E where
  top := 1
  le_top a := ⟨aᶜ, perp_compl a, add_compl_eq_one a⟩



end EffectAlgebra
