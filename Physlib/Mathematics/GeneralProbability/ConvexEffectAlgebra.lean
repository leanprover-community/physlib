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

open unitInterval NNReal

namespace GeneralProbability

class ConvexEffectAlgebra (E : Type*) [MulAction I E] extends EffectAlgebra E where
  smul_perp_smul' : ∀ (a b : E) {s t : I}, (s : ℝ) + t ∈ I → s • a ⟂ t • b
  add_smul' : ∀ (a : E) {s t : I},
    (h : (s : ℝ) + t ∈ I) → (⟨(s : ℝ) + t, h⟩ : I) • a = s • a + t • a

section ConvexEffectAlgebra

variable {E : Type*} [MulAction I E] [ConvexEffectAlgebra E]



end ConvexEffectAlgebra

end GeneralProbability
