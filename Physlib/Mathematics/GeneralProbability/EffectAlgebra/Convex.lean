/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Physlib.Mathematics.GeneralProbability.EffectAlgebra.Basic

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

class ConvexEffectAlgebra (E : Type*) extends EffectAlgebra E, Module ℝ≥0 E where
  protected smul_perp_left (s t : ℝ≥0) (a : E) : s + t ≤ 1 → s • a ⟂ t • a
  protected smul_perp_right (t : ℝ≥0) (a b : E) : a ⟂ b → t • a ⟂ t • b

section ConvexEffectAlgebra

variable {E : Type*} [ConvexEffectAlgebra E]

end ConvexEffectAlgebra

end GeneralProbability
