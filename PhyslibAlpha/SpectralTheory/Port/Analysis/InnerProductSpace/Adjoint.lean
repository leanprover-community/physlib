/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The defining property of the adjoint, in `star` form

The adjoint identity for the inner product in the right slot.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/Adjoint.lean`, with the author's permission.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The defining property of the adjoint, stated for `star` on the C⋆-algebra `E →L[𝕜] E`. -/
theorem star_inner_right (A : E →L[𝕜] E) (x y : E) :
    inner 𝕜 x (star A y) = inner 𝕜 (A x) y := by
  rw [star_eq_adjoint]; exact adjoint_inner_right A x y

end ContinuousLinearMap

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

end LinearMap
