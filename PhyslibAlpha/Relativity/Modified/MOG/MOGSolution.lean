/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
public import PhyslibAlpha.Relativity.Modified.MOG.ProcaResidual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Pointwise solutions of the STVG field equations

Pointwise field data and the predicate that the modified Einstein and Proca equations hold.

## i. Overview

At a point, the STVG field equations involve the coupled Einstein-side quantity `Ecouple`, the
source component `T`, the divergence `div B` of the field strength, the scalar mass `μ` and the
vector component `φ_ν`. The solution predicate packages these data and requires both the modified
Einstein residual and the Proca residual to vanish.

## ii. Key results

- `STVGSolutionData` : pointwise data for the STVG field equations.
- `IsMOGSolution` : the modified Einstein and Proca equations hold at a point.

## iii. Table of contents

- A. Pointwise solution data

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open Dimension
open GeneralRelativity.Modified.Common

/-! ## A. Pointwise solution data -/

/-- The pointwise data needed to state the STVG field equations are the gravitational constant,
the coupled Einstein-side quantity, the matter source, and the divergence, mass and vector
component entering the Proca equation. -/
structure STVGSolutionData where
  /-- Newton's gravitational constant in the chosen unit system. -/
  G : GravitationalConstant
  /-- The coupled Einstein-side quantity `E_couple`. -/
  Ecouple : ℝ
  /-- The matter source component `T`. -/
  T : ℝ
  /-- The divergence `div B` of the field strength. -/
  divB : ℝ
  /-- The scalar mass field `μ`, of dimension `L⁻¹`. -/
  mu : WithDim L𝓭⁻¹ ℝ
  /-- The massive-vector component `φ_ν`. -/
  phiComp : ℝ

/-- A point at which the STVG field equations hold. -/
structure IsMOGSolution (D : STVGSolutionData) : Prop where
  /-- The modified Einstein equation holds. -/
  einstein_eq : modifiedEinsteinResidual D.G D.Ecouple D.T = 0
  /-- The Proca equation holds. -/
  proca_eq : pointwiseProcaResidual D.divB D.mu D.phiComp = 0

end MOG

end GeneralRelativity.Modified
