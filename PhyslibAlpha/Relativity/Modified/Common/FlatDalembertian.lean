/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# The flat d'Alembertian

The flat-frame d'Alembertian `□ f = ∂_0² f - ∇² f` of a scalar field, shared by the
modified-gravity theories that work in a flat frame.

## i. Overview

In a flat frame the d'Alembertian of a scalar field `f` is the contraction
`□ f = ∑ μ, η^{μμ} ∂_μ ∂_μ f` with the diagonal Minkowski entries `η^{μμ}` in the `+---`
convention. The timelike term is `∂_0² f` and the spatial terms are `-∂_i² f`, so `□ f` is
the wave operator of the flat frame.

## ii. Key results

- `flatDalembertian` : the flat d'Alembertian `□ f = ∂_0² f - ∇² f` of a scalar field.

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

The flat d'Alembertian sums the second derivatives with the diagonal Minkowski signs of the
`+---` convention.

-/

/-- The flat d'Alembertian `∂_0² - ∇² f = ∑ μ, η^{μμ} ∂_μ ∂_μ f` of a scalar field. -/
noncomputable def flatDalembertian (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * SpaceTime.deriv μ (SpaceTime.deriv μ f) x

end Common

end Modified

end GeneralRelativity
