/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.EinsteinResidual
public import PhyslibAlpha.Relativity.Modified.Common.MinkowskiDiag
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The MOG action and Proca residual at a point

The pointwise STVG action density and Proca field-equation residual.

## i. Overview

The gravitational sector combines the Einstein term with a Proca mass term and a scalar
potential. The Proca equation is recorded as a residual with the divergence of the field strength
and the vector component supplied as data.

## ii. Key results

- `stvgActionDensity`, `pointwiseProcaResidual` : the action density and the Proca residual at a
  point.

## iii. Table of contents

- A. The STVG action and Proca residual at a point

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

open Dimension
open GeneralRelativity.Modified.Common

/-! ## A. The STVG action and Proca residual at a point -/

/-- The gravitational sector of the STVG action density at a point:
`R / (16 π G) - B² / 4 + μ² φ² / 2 - V`, with `G` the gravitational constant, `B²` the squared
field strength, `φ² = φ_μ φ^μ` and `V` the scalar potential. The matter coupling is not included. -/
noncomputable def stvgActionDensity (G : GravitationalConstant) (R B2 phiSq : ℝ)
    (mu : WithDim L𝓭⁻¹ ℝ) (V : ℝ) : ℝ :=
  R / (16 * Real.pi * (G : ℝ)) - B2 / 4 + mu.val ^ 2 * phiSq / 2 - V

/-- The Proca field equation `div B + μ² φ = 0` in one frame component, with the divergence of the
field strength and the vector component supplied. -/
noncomputable def pointwiseProcaResidual (divB : ℝ) (mu : WithDim L𝓭⁻¹ ℝ)
    (phiComp : ℝ) : ℝ :=
  divB + mu.val ^ 2 * phiComp

/-- At zero mass the pointwise Proca equation is the Maxwell equation `div B = 0`. -/
lemma pointwiseProcaResidual_mu_zero_eq_zero_iff (divB phiComp : ℝ) :
    pointwiseProcaResidual divB (⟨0⟩ : WithDim L𝓭⁻¹ ℝ) phiComp = 0 ↔ divB = 0 := by
  simp [pointwiseProcaResidual]

end MOG

end GeneralRelativity.Modified
