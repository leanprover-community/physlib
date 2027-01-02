/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Units.WithDim.Basic

/-!

# The pointwise Proca residual

The pointwise Proca field-equation residual of the STVG vector field.

## i. Overview

The Proca equation `div B + μ² φ = 0` relates the divergence of the field strength to the
massive-vector component. At zero scalar mass, it reduces to the Maxwell equation `div B = 0`.

## ii. Key results

- `pointwiseProcaResidual` : the Proca field-equation residual at a point.
- `pointwiseProcaResidual_mu_zero_eq_zero_iff` : the Maxwell limit at zero scalar mass.

## iii. Table of contents

- A. The Proca residual at a point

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

## A. The Proca residual at a point

-/

/-- The Proca field equation `div B + μ² φ = 0` in one frame component, with the divergence of the
field strength and the vector component supplied as data. -/
noncomputable def pointwiseProcaResidual (divB : ℝ) (mu : WithDim L𝓭⁻¹ ℝ)
    (phiComp : ℝ) : ℝ :=
  divB + mu.val ^ 2 * phiComp

/-- At zero mass the pointwise Proca equation is the Maxwell equation `div B = 0`. -/
lemma pointwiseProcaResidual_mu_zero_eq_zero_iff (divB phiComp : ℝ) :
    pointwiseProcaResidual divB (⟨0⟩ : WithDim L𝓭⁻¹ ℝ) phiComp = 0 ↔ divB = 0 := by
  simp [pointwiseProcaResidual]

end MOG

end GeneralRelativity.Modified
