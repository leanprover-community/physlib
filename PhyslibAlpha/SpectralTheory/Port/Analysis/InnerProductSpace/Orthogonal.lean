/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The double orthogonal complement, without an instance

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/Orthogonal.lean`, with the author's permission.
-/

@[expose] public section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- `Kᗮᗮ = K` for a closed submodule. The instance-free companion of
`Submodule.orthogonal_orthogonal`, which asks for `[K.HasOrthogonalProjection]`: that instance
does follow from closedness here, but `IsClosed` is a hypothesis and not a class, so the
implication cannot itself be an instance. -/
theorem IsClosed.orthogonal_orthogonal {K : Submodule 𝕜 E} (hK : IsClosed (K : Set E)) :
    Kᗮᗮ = K := by
  have := hK.completeSpace_coe
  exact K.orthogonal_orthogonal
