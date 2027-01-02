/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
public import PhyslibAlpha.Relativity.Modified.TeVeS.Basic
public import PhyslibAlpha.Relativity.Modified.TeVeS.Disformal
public import PhyslibAlpha.Relativity.Modified.TeVeS.ScalarEquation
import Mathlib.Tactic.Ring

/-!

# The TeVeS action and field equations

The TeVeS action densities, field-equation residuals, and solution conditions.

## i. Overview

The TeVeS action couples the Einstein term to the aether-projected scalar gradient and a scalar
potential. Varying it gives a projected scalar equation and a modified Einstein equation whose
scalar and vector stress contributions are supplied as data, so the equations are stated as
residuals rather than derived. The modified Einstein residual is the shared
`modifiedEinsteinResidual` from `Modified/Common/EinsteinResidual`.

In the rest-frame aether `U = ∂_t`, the action density on the spatial scalar gradient is
`tevesActionDensity_restFrame`. General scalar free functions and the aether kinetic term are
included in `tevesFreeActionDensity` and `tevesFullActionDensity`.

## ii. Key results

- `tevesActionDensity`, `tevesActionDensity_eq`, `tevesActionDensity_restFrame` : the TeVeS
  action density and its rest-frame form in terms of the spatial scalar gradient.
- `tevesFreeActionDensity`, `tevesFreeActionDensity_eq`,
  `tevesFreeActionDensity_eq_actionDensity`, `tevesFullActionDensity` : the free scalar action
  density with a general free function, its reduction to `tevesActionDensity`, and the action
  with the aether kinetic term.
- `tevesScalarResidual`, `tevesScalarResidual_eq_zero_iff`, `IsTeVeSSolution` : the scalar
  equation residual and a point at which it and the shared `modifiedEinsteinResidual` hold.

## iii. Table of contents

- A. The TeVeS action densities
- B. Rest-frame scalar gradient and field equations

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open Metrics.Conformal
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!
## A. The TeVeS action densities

The action density has the Einstein term, the projected scalar kinetic term, and a scalar
potential. The free and full action densities replace the fixed quadratic kinetic term by a
general free function and add the aether kinetic term.
-/

/-- The TeVeS action density at a point:
`R / (16 π G) - (1/2) (g^{μν} - U^μ U^ν) ∂_μ φ ∂_ν φ - V`, with the projected kinetic term and the
scalar potential `V` supplied and `G` the gravitational constant. The matter coupling to the
disformal metric is not included. -/
noncomputable def tevesActionDensity (G : GravitationalConstant) (R gradPhiSq V : ℝ) : ℝ :=
  R / (16 * Real.pi * (G : ℝ)) - gradPhiSq / 2 - V

/-- Evaluation of the TeVeS action density. -/
lemma tevesActionDensity_eq (G : GravitationalConstant) (R gradPhiSq V : ℝ) :
    tevesActionDensity G R gradPhiSq V =
      R / (16 * Real.pi * (G : ℝ)) - gradPhiSq / 2 - V := rfl

/-- The TeVeS scalar action density with a general scalar free function `F` evaluated at
`k = q^{μν} ∂_μ φ ∂_ν φ`: `R / (16 π G) + F k - V`. -/
noncomputable def tevesFreeActionDensity (G : GravitationalConstant) (F : ℝ → ℝ)
    (R V k : ℝ) : ℝ :=
  R / (16 * Real.pi * (G : ℝ)) + F k - V

/-- Evaluation of the TeVeS free scalar action density. -/
lemma tevesFreeActionDensity_eq (G : GravitationalConstant) (F : ℝ → ℝ) (R V k : ℝ) :
    tevesFreeActionDensity G F R V k = R / (16 * Real.pi * (G : ℝ)) + F k - V := rfl

/-- With the quadratic free function `F(k) = -k/2`, the free scalar action density is the earlier
`tevesActionDensity`. -/
lemma tevesFreeActionDensity_eq_actionDensity (G : GravitationalConstant) (R V k : ℝ) :
    tevesFreeActionDensity G (fun k => -k / 2) R V k = tevesActionDensity G R k V := by
  rw [tevesFreeActionDensity_eq, tevesActionDensity_eq]
  ring

/-- The TeVeS action density with the aether kinetic term `-K F² / (16 π G)`: the scalar free
function `F` and the aether kinetic coefficient `K` are supplied as data. -/
noncomputable def tevesFullActionDensity (G : GravitationalConstant) (F : ℝ → ℝ)
    (R V K k aetherSq : ℝ) : ℝ :=
  tevesFreeActionDensity G F R V k - K * aetherSq / (16 * Real.pi * (G : ℝ))

/-!
## B. Rest-frame scalar gradient and field equations

In the aether rest frame the projected gradient is purely spatial. The field equations are
written as residuals that vanish at a solution.
-/

/-- The TeVeS action density in the aether rest frame, expressed through the spatial gradient
of the scalar field. -/
lemma tevesActionDensity_restFrame (G : GravitationalConstant) (R V : ℝ)
    (dphi : Fin 1 ⊕ Fin 3 → ℝ) :
    tevesActionDensity G R (projectedGradSq dphi) V =
      R / (16 * Real.pi * (G : ℝ)) + (∑ i : Fin 3, dphi (Sum.inr i) ^ 2) / 2 - V := by
  rw [tevesActionDensity, projectedGradSq_eq]
  ring

/-- A point at which the TeVeS field equations hold. -/
structure IsTeVeSSolution (G : GravitationalConstant) (Ecouple T projBox source : ℝ) : Prop where
  /-- The modified Einstein equation holds. -/
  einstein_eq : modifiedEinsteinResidual G Ecouple T = 0
  /-- The scalar equation holds. -/
  scalar_eq : tevesScalarResidual projBox source = 0

end TeVeS

end Modified

end GeneralRelativity
