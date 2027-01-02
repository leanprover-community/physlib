/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# The squared Minkowski scalar gradient

The squared gradient `(∂f)² = ∂_0 f ∂^0 f - ∇f · ∇f` of a scalar field in a flat frame, shared
by the modified-gravity theories that work in a flat frame.

## i. Overview

In a flat frame the Minkowski norm squared of the gradient of a scalar field `f` is
`(∂f)² = ∑ μ, η^{μμ} (∂_μ f)²` with the diagonal Minkowski entries `η^{μμ}` in the `+---`
convention. The timelike term enters with a plus sign and the spatial terms with a minus sign,
which gives the scalar kinetic term of a flat-frame action density.

## ii. Key results

- `minkowskiScalarGradientSquared` : the squared gradient `(∂f)² = ∑ μ, η^{μμ} (∂_μ f)²`.

## iii. Table of contents

- A. Definition

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.3. [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

open SpaceTime
open scoped SpaceTime

/-!

## A. Definition

The squared gradient sums the squares of the first derivatives with the diagonal Minkowski
signs of the `+---` convention.

-/

/-- The squared gradient `(∂f)² = ∑ μ, η^{μμ} (∂_μ f)²` of a scalar field in a flat frame. -/
noncomputable def minkowskiScalarGradientSquared (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * (SpaceTime.deriv μ f x) ^ 2

end Common

end Modified

end GeneralRelativity
