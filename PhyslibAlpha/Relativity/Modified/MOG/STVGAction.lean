/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The MOG action and field equations at a point

The pointwise STVG action density, Proca and modified Einstein residuals, and their solutions.

## i. Overview

The gravitational action combines the Einstein term with a Proca mass term and a scalar
potential. Its field equations are recorded as residuals with the stress contributions supplied
as data; the modified Einstein component is the shared `modifiedEinsteinResidual` from
`Modified/Common/EinsteinResidual`, and the flat Minkowski diagonal is the shared `minkowskiDiag`
from `Modified/Common/MinkowskiDiag`.

## ii. Key results

- `stvgActionDensity`, `procaResidual` : the action density and the Proca residual.
- `IsMogSolution` : a solution point at which the Proca equation and the shared
  `modifiedEinsteinResidual` hold.

## iii. Table of contents

- A. The STVG action and field equations at a point

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* J. W. Moffat, *A Modified Gravity and Its Consequences for the Solar System, Astrophysics and
  Cosmology*, *International Journal of Modern Physics D* 16, pp. 2075-2097 (2007), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0608074#page=2). [ref: Moffat2007MOG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open GeneralRelativity.Modified.Common



/-!

## A. The STVG action and field equations at a point

The gravitational sector combines the Einstein term with a Proca mass term and a scalar potential.
Varying it gives the Proca equation for the massive vector and a modified Einstein equation whose
vector and scalar stress contributions are supplied as data, so the equations are stated as
residuals rather than derived. The modified Einstein residual is the shared
`modifiedEinsteinResidual` from `Modified/Common/EinsteinResidual`.

-/

/-- The gravitational sector of the STVG action density at a point:
`R / (16 π G) - B² / 4 + μ² φ² / 2 - V`, with `G` the running coupling, `B²` the squared field
strength, `φ² = φ_μ φ^μ` and `V` the scalar potential. The matter coupling is not included. -/
noncomputable def stvgActionDensity (G R B2 phiSq mu V : ℝ) : ℝ :=
  R / (16 * Real.pi * G) - B2 / 4 + mu ^ 2 * phiSq / 2 - V

/-- The Proca field equation `div B + μ² φ = 0` in one frame component, with the divergence of the
field strength and the vector component supplied. -/
noncomputable def procaResidual (divB mu phiComp : ℝ) : ℝ :=
  divB + mu ^ 2 * phiComp

/-- At zero mass the Proca equation is the Maxwell equation `div B = 0`. -/
lemma procaResidual_mu_zero_eq_zero_iff (divB phiComp : ℝ) :
    procaResidual divB 0 phiComp = 0 ↔ divB = 0 := by
  simp [procaResidual]

/-- A point at which the STVG field equations hold, with gravitational constant `G`. -/
structure IsMogSolution (G : GravitationalConstant) (Ecouple T divB mu phiComp : ℝ) : Prop where
  /-- The modified Einstein equation holds. -/
  einstein_eq : modifiedEinsteinResidual G Ecouple T = 0
  /-- The Proca equation holds. -/
  proca_eq : procaResidual divB mu phiComp = 0

end MOG

end GeneralRelativity.Modified
