/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

# The STVG action density at a point

The pointwise gravitational-sector STVG action density.

## i. Overview

The gravitational sector combines the Einstein term with a Proca mass term and a scalar
potential. The matter coupling is not included.

## ii. Key results

- `stvgActionDensity` : the gravitational-sector STVG action density at a point.

## iii. Table of contents

- A. The STVG action density at a point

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

/-!

## A. The STVG action density at a point

-/

/-- The gravitational sector of the STVG action density at a point, given by
`R / (16 π G) - B² / 4 + μ² φ² / 2 - V`. Here `G` is the gravitational constant, `B²` is the
squared field strength, `φ² = φ_μ φ^μ` and `V` is the scalar potential. The matter coupling is not
included. -/
noncomputable def stvgActionDensity (G : GravitationalConstant) (R B2 phiSq : ℝ)
    (mu : WithDim L𝓭⁻¹ ℝ) (V : ℝ) : ℝ :=
  R / (16 * Real.pi * (G : ℝ)) - B2 / 4 + mu.val ^ 2 * phiSq / 2 - V

end MOG

end GeneralRelativity.Modified
