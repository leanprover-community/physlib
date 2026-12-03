/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The defining property of the adjoint, in `star` form

`ContinuousLinearMap.adjoint_inner_left` and `adjoint_inner_right` state the defining property of
the adjoint in terms of `adjoint`.  On the endomorphism algebra `E →L[𝕜] E` the adjoint *is* the
star operation (`ContinuousLinearMap.star_eq_adjoint`) and it is the `star` spelling one meets
when the algebra is handled as a C⋆-algebra: elements arrive as `star A`, not as `A†`.

Mathlib records only the `adjoint` spelling, so every such site has to re-derive the `star` one,
invariably as `simpa [star_eq_adjoint] using adjoint_inner_right ..`; mathlib does this itself in
`Analysis/InnerProductSpace/Adjoint.lean`.  These are the two lemmas that make that unnecessary.

## Main results

* `ContinuousLinearMap.star_inner_left`, `ContinuousLinearMap.star_inner_right`
* `LinearMap.star_inner_left`, `LinearMap.star_inner_right`

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/Adjoint.lean`, with the author's permission.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The defining property of the adjoint, stated for `star` on the C⋆-algebra `E →L[𝕜] E`. -/
theorem star_inner_left (A : E →L[𝕜] E) (x y : E) :
    inner 𝕜 (star A y) x = inner 𝕜 y (A x) := by
  rw [star_eq_adjoint]; exact adjoint_inner_left A x y

/-- The defining property of the adjoint, stated for `star` on the C⋆-algebra `E →L[𝕜] E`. -/
theorem star_inner_right (A : E →L[𝕜] E) (x y : E) :
    inner 𝕜 x (star A y) = inner 𝕜 (A x) y := by
  rw [star_eq_adjoint]; exact adjoint_inner_right A x y

end ContinuousLinearMap

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The defining property of the adjoint, stated for `star` on the ⋆-algebra `E →ₗ[𝕜] E`. -/
theorem star_inner_left (A : E →ₗ[𝕜] E) (x y : E) :
    inner 𝕜 (star A y) x = inner 𝕜 y (A x) := by
  rw [star_eq_adjoint]; exact adjoint_inner_left A x y

/-- The defining property of the adjoint, stated for `star` on the ⋆-algebra `E →ₗ[𝕜] E`. -/
theorem star_inner_right (A : E →ₗ[𝕜] E) (x y : E) :
    inner 𝕜 x (star A y) = inner 𝕜 (A x) y := by
  rw [star_eq_adjoint]; exact adjoint_inner_right A x y

end LinearMap
