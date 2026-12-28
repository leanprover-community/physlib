/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.SpaceAndTime.Time.Basic
/-!

# The equation-of-state parameter

## i. Overview

The equation-of-state parameter `w` of a cosmic fluid is the ratio `p / (ρ c²)` of its pressure
to its energy density. This file defines the type `EquationOfStateParameter` of
equation-of-state parameters as functions of cosmic time, and the constant one. The condition
`p = w ρ c²` on a cosmic fluid is `CosmicFluid.EquationOfState` of
`Physlib.Cosmology.FLRW.MatterContent`.

## ii. Key results

- `EquationOfStateParameter`: the equation-of-state parameter `w` as a function of time.
- `EquationOfStateParameter.const`: the constant equation-of-state parameter.

## iii. Table of contents

- A. The equation-of-state parameter
- B. The constant equation-of-state parameter

## iv. References

* D. Tong, Cosmology, Cambridge Part II lecture notes (2019), Section 1.2.1 (the equation of
  state `P = w ρ` of (1.35)),
  https://davidtong.org/pdfs/teaching/cosmology/cosmo.pdf [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology

/-!

## A. The equation-of-state parameter

-/

/-- The equation-of-state parameter `w` of a cosmic fluid as a function of cosmic time: the ratio
  `p / (ρ c²)` of the pressure to the energy density. -/
structure EquationOfStateParameter where
  /-- The value of the equation-of-state parameter at each cosmic time. -/
  val : Time → ℝ

namespace EquationOfStateParameter

instance : CoeFun EquationOfStateParameter (fun _ => Time → ℝ) := ⟨fun w => w.val⟩

/-- Two equation-of-state parameters with the same value at all times are equal. -/
@[ext]
lemma ext {w w' : EquationOfStateParameter} (h : ∀ t, w t = w' t) : w = w' := by
  cases w
  cases w'
  congr
  exact funext h

/-!

## B. The constant equation-of-state parameter

-/

/-- The constant equation-of-state parameter `w`, giving a barotropic equation of state: dust
  (`w = 0`), radiation (`w = 1/3`) and vacuum energy (`w = -1`). -/
def const (w : ℝ) : EquationOfStateParameter := ⟨fun _ => w⟩

/-- The constant equation-of-state parameter `w` has the value `w` at all times. -/
@[simp]
lemma const_apply (w : ℝ) (t : Time) : const w t = w := rfl

end EquationOfStateParameter

end Cosmology
