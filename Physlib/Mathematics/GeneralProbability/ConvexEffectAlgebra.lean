/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Physlib.Mathematics.GeneralProbability.EffectAlgebra
public import Mathlib.Topology.UnitInterval

/-!

#

## i. Overview


## ii. Key results


## iii. Table of contents


## iv. References

-/

@[expose] public section

open NNReal

namespace GeneralProbability

class ConvexEffectAlgebra (E : Type*) [SMul ℝ≥0 E] extends EffectAlgebra E where
  smul_comm' : ∀ (a : E) {s t : ℝ≥0}, s ≤ 1 → t ≤ 1 → s • (t • a) = t • (s • a)
  smul_perp_smul_left' : ∀ (a b : E) {s t : ℝ≥0}, s + t ≤ 1 → s • a ⟂ t • b
  add_smul' : ∀ (a : E) {s t : ℝ≥0}, s + t ≤ 1 → (s + t) • a = s • a + t • a
  smul_perp_smul_right' : ∀ (a b : E) {t : ℝ≥0}, a ⟂ b → t • a ⟂ t • b
  smul_add' : ∀ (a b : E) {t : ℝ≥0}, a ⟂ b → t • (a + b) = t • a + t • b
  one_smul' : ∀ (a : E), (1 : ℝ≥0) • a = a

section ConvexEffectAlgebra

variable {E : Type*} [SMul ℝ≥0 E] [ConvexEffectAlgebra E]

lemma smul_comm_of_le (a : E) {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) : s • (t • a) = t • (s • a) :=
  ConvexEffectAlgebra.smul_comm' a hs ht

lemma smul_perp_smul_left (a b : E) {s t : ℝ≥0} (h : s + t ≤ 1) : s • a ⟂ t • b :=
  ConvexEffectAlgebra.smul_perp_smul_left' a b h

lemma add_smul_of_le (a : E) {s t : ℝ≥0} (h : s + t ≤ 1) : (s + t) • a = s • a + t • a :=
  ConvexEffectAlgebra.add_smul' a h

lemma smul_perp_smul_right (a b : E) {t : ℝ≥0} (h : a ⟂ b) : t • a ⟂ t • b :=
  ConvexEffectAlgebra.smul_perp_smul_right' a b h

lemma smul_add_of_perp (a b : E) {t : ℝ≥0} (h : a ⟂ b) : t • (a + b) = t • a + t • b :=
  ConvexEffectAlgebra.smul_add' a b h

lemma one_smul (a : E) : (1 : ℝ≥0) • a = a := ConvexEffectAlgebra.one_smul' a

end ConvexEffectAlgebra

end GeneralProbability
