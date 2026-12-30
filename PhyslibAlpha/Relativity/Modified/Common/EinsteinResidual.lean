/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant

/-!

# The modified Einstein equation residual

The modified Einstein residual `E_couple - 8 π G T` shared by the modified-gravity theories.

## i. Overview

In a modified-gravity theory the Einstein equation acquires stress contributions from the extra
fields. Writing all of them as a single coupled Einstein-side quantity `E_couple`, one component of
the field equation is `E_couple = 8 π G T`, with `G : GravitationalConstant` the gravitational
constant and `T` the source component. The equation is written in units with `c = 1`, so the
prefactor is `8 π G` instead of `8 π G / c⁴`. This module records the residual and its vanishing
condition once for all such theories.

## ii. Key results

- `modifiedEinsteinResidual` : the residual `E_couple - 8 π G T`.
- `modifiedEinsteinResidual_eq_zero_iff` : vanishing of the residual is equivalent to the modified
  Einstein equation.

## iii. Table of contents

- A. Definition and zero condition

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. Definition and zero condition

The residual measures the mismatch between the coupled Einstein-side quantity and the `8 π G T`
source; it vanishes exactly when the modified Einstein equation holds.

-/

/-- One component of the modified Einstein equation `G_{μν} = 8 π G T_{μν}`, with the extra-field
stress contributions folded into `Ecouple`, written as the residual `Ecouple - 8 π G T` where `G` is
the gravitational constant. This expression assumes units with `c = 1`; with a general speed of
light the source term carries the prefactor `8 π G / c⁴`. -/
noncomputable def modifiedEinsteinResidual (G : GravitationalConstant) (Ecouple T : ℝ) : ℝ :=
  Ecouple - 8 * Real.pi * (G : ℝ) * T

/-- The modified Einstein equation holds exactly when the coupled Einstein tensor equals `8 π G`
times the source, in units with `c = 1`. -/
lemma modifiedEinsteinResidual_eq_zero_iff (G : GravitationalConstant) (Ecouple T : ℝ) :
    modifiedEinsteinResidual G Ecouple T = 0 ↔ Ecouple = 8 * Real.pi * (G : ℝ) * T := by
  rw [modifiedEinsteinResidual, sub_eq_zero]

end Common

end Modified

end GeneralRelativity
