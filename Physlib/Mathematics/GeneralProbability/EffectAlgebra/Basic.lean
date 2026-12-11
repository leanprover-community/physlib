/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Mathlib.Basic.Real.Basic

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

namespace GeneralProbability

class GeneralizedEffectAlgebra (E : Type*) extends AddCommMonoid E, Sub E, PartialOrder E where
  protected isBot_zero (a : E) : 0 ≤ a
  protected tsub_le_iff_right (a b c : E) : a - b ≤ c ↔ a ≤ c + b
  protected tsub_add_le_of_le {a b : E} : a ≤ b → b - a + a ≤ b

section GeneralizedEffectAlgebra

variable {E : Type*} [GeneralizedEffectAlgebra E]

instance : OrderedSub E where
  tsub_le_iff_right := GeneralizedEffectAlgebra.tsub_le_iff_right

instance : CanonicallyOrderedAdd E where
  exists_add_of_le {a b} h := ⟨b - a,
    add_comm a _ ▸ le_antisymm le_tsub_add (GeneralizedEffectAlgebra.tsub_add_le_of_le h)⟩
  le_add_self a b := by
    rw [← tsub_le_iff_right]
    apply le_trans _ (GeneralizedEffectAlgebra.isBot_zero b)
    rw [tsub_le_iff_right, zero_add]
  le_self_add a b := by
    rw [← tsub_le_iff_left]
    apply le_trans _ (GeneralizedEffectAlgebra.isBot_zero b)
    rw [tsub_le_iff_right, zero_add]

lemma tsub_add_le_of_le {a b : E} (h : a ≤ b) : b - a + a ≤ b :=
  GeneralizedEffectAlgebra.tsub_add_le_of_le h

lemma add_le_of_le_tsub {a b c : E} (h₁ : b ≤ c) (h₂ : a ≤ c - b) : a + b ≤ c := by
  rw [← tsub_add_cancel_of_le h₁]
  exact add_le_add_left h₂ b

lemma add_lt_of_lt_tsub {a b c : E} (h₁ : b ≤ c) (h₂ : a < c - b) : a + b < c := by
  rw [lt_iff_le_and_ne] at *
  refine ⟨add_le_of_le_tsub h₁ h₂.1 , ?_⟩
  by_contra h
  apply h₂.2
  apply le_antisymm h₂.1
  rw [tsub_le_iff_right, h]

end GeneralizedEffectAlgebra

class EffectAlgebra (E : Type*) extends GeneralizedEffectAlgebra E, One E where
  protected isTop_one (a : E) : a ≤ 1
  protected le_add_tsub_of_le_tsub {a b : E} : a ≤ 1 - b → b ≤ b + a - a

section EffectAlgebra

variable {E : Type*} [EffectAlgebra E]

lemma isTop_one : IsTop (1 : E) := fun a ↦ EffectAlgebra.isTop_one a

lemma add_tsub_cancel_right_of_le_tsub {a b : E} (h : a ≤ 1 - b) : b + a - a = b :=
  le_antisymm add_tsub_le_right (EffectAlgebra.le_add_tsub_of_le_tsub h)

lemma add_tsub_cancel_left_of_le_tsub {a b : E} (h : a ≤ 1 - b) : a + b - a = b :=
  add_comm a _ ▸ add_tsub_cancel_right_of_le_tsub h

lemma le_tsub_of_add_le {a b c : E} (h₁ : b ≤ 1 - a) (h₂ : a + b ≤ c) : a ≤ c - b := by
  rw [← add_tsub_cancel_right_of_le_tsub h₁]
  exact tsub_le_tsub h₂ (le_refl b)

lemma lt_tsub_of_add_lt {a b c : E} (h₁ : b ≤ 1 - a) (h₂ : a + b < c) : a < c - b := by
  rw [lt_iff_le_and_ne] at *
  refine ⟨le_tsub_of_add_le h₁ h₂.1 , ?_⟩
  by_contra h
  apply h₂.2
  rw [h, tsub_add_cancel_iff_le]
  apply le_trans _ h₂.1
  exact self_le_add_left b a

lemma tsub_tsub_cancel_of_le {a b : E} (h : a ≤ b) : b - (b - a) = a := by
  apply le_antisymm tsub_tsub_le
  apply le_tsub_of_add_le (tsub_le_tsub (isTop_one b) (le_refl a))
  exact add_comm a _ ▸ GeneralizedEffectAlgebra.tsub_add_le_of_le h

section compl

instance : Compl E where
  compl a := 1 - a

lemma compl_def (a : E) : aᶜ = 1 - a := rfl

@[simp]
lemma zero_compl : (0 : E)ᶜ = 1 := tsub_zero _

@[simp]
lemma one_compl : (1 : E)ᶜ = 0 := tsub_self _

@[simp]
lemma add_compl (a : E) : a + aᶜ = 1 := add_tsub_cancel_of_le (isTop_one a)

@[simp]
lemma compl_add (a : E) : aᶜ + a = 1 := tsub_add_cancel_of_le (isTop_one a)

@[simp]
lemma compl_compl (a : E) : aᶜᶜ = a := tsub_tsub_cancel_of_le (isTop_one a)

lemma compl_involutive : Function.Involutive (compl : E → E) := compl_compl

lemma compl_injective : Function.Injective (compl : E → E) := compl_involutive.injective

lemma compl_surjective : Function.Surjective (compl : E → E) := compl_involutive.surjective

lemma compl_strictAnti : StrictAnti (compl : E → E) := by
  apply Antitone.strictAnti_of_injective _ compl_injective
  intro _ _ _
  apply le_tsub_of_add_le _ (isTop_one _)
  rwa [← compl_def, compl_compl]

lemma compl_antitone : Antitone (compl : E → E) := compl_strictAnti.antitone

lemma le_compl_iff (a b : E) : a ≤ bᶜ ↔ b ≤ aᶜ :=
  ⟨fun h ↦ le_tsub_of_add_le h (isTop_one _), fun h ↦ le_tsub_of_add_le h (isTop_one _)⟩

lemma compl_le_iff (a b : E) : aᶜ ≤ b ↔ bᶜ ≤ a := by
  simpa using le_compl_iff aᶜ bᶜ

lemma lt_iff_compl_lt_compl {a b : E} : a < b ↔ bᶜ < aᶜ := by
  refine ⟨fun h ↦ compl_strictAnti h, fun h ↦ ?_⟩
  simpa using compl_strictAnti h

lemma add_lt_one_of_lt_compl {a b : E} (h : a < bᶜ) : a + b < 1 :=
  add_lt_of_lt_tsub (isTop_one b) h

lemma compl_le_iff_add_eq_one (a b : E) : aᶜ ≤ b ↔ a + b = 1 := by
  constructor <;> intro h
  · apply le_antisymm (isTop_one _)
    rw [← add_compl a]
    exact add_le_add_right h a
  · rw [compl_def, tsub_le_iff_left, h]

end compl

section perp

def perp (a b : E) : Prop := a ≤ bᶜ

scoped infixl:65 " ⟂ " => perp

lemma perp_def {a b : E} : a ⟂ b ↔ a ≤ bᶜ := Iff.rfl

lemma le_iff_perp_compl (a b : E) : a ≤ b ↔ a ⟂ bᶜ := by
  simpa using (perp_def (b := bᶜ)).symm

lemma perp_comm {a b : E} (h : a ⟂ b) : b ⟂ a := by
  simpa using perp_def.mpr (compl_antitone h)

lemma perp_comm_iff {a b : E} : a ⟂ b ↔ b ⟂ a := ⟨perp_comm, perp_comm⟩

lemma zero_perp (a : E) : 0 ⟂ a := isBot_zero _

lemma perp_zero (a : E) : a ⟂ 0 := perp_comm (isBot_zero _)

lemma compl_perp (a : E) : aᶜ ⟂ a := perp_def.mpr (le_refl _)

lemma perp_compl (a : E) : a ⟂ aᶜ := perp_comm (compl_perp a)

lemma eq_zero_of_perp_one {a : E} (h : a ⟂ 1) : a = 0 := by
  rw [perp_def, one_compl] at h
  exact le_zero_iff.mp h

lemma eq_zero_of_one_perp {a : E} (h : 1 ⟂ a) : a = 0 :=
  eq_zero_of_perp_one (perp_comm h)

lemma eq_compl_of_add_eq_one_and_perp {a b : E} (h_perp : a ⟂ b) (h_add : a + b = 1) : a = bᶜ := by
  apply le_antisymm h_perp
  rw [compl_def, tsub_le_iff_right, h_add]

lemma tadd_right_cancel_of_perp {a b c : E} (hba : b ⟂ a) (hca : c ⟂ a) (h : b + a = c + a) :
    b = c := by
  rw [← add_tsub_cancel_right_of_le_tsub (perp_comm hba), h,
    add_tsub_cancel_right_of_le_tsub (perp_comm hca)]

lemma tadd_left_cancel_of_perp {a b c : E} (hab : a ⟂ b) (hac : a ⟂ c) (h : a + b = a + c) :
    b = c := by
  apply tadd_right_cancel_of_perp (perp_comm hab) (perp_comm hac)
  rwa [add_comm b, add_comm c]

end perp

end EffectAlgebra

end GeneralProbability
