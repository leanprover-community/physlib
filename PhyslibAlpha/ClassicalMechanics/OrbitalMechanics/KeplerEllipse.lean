/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.BinaryStar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# Kepler's first law
Conserved quantities for relative motion in a Newtonian gravitational field.

## i. Overview

The gravitational parameter `μ` for the relative motion of a binary is the product of
the gravitational constant and the sum of the masses. All energies and angular momenta
below are per unit reduced mass. The Laplace-Runge-Lenz vector is scaled so that its
norm is `μ` times the eccentricity. Its expression uses inner products instead of a
three-dimensional cross product.

## ii. Key results

- `Kepler.hasDerivAt_specificEnergy` gives the rate of change of the specific energy.
- `Kepler.hasDerivAt_rungeLenz` gives the rate of change of the Laplace-Runge-Lenz vector.

## iii. Table of contents

- A. Kepler invariants

## iv. References

* Goldstein, Poole and Safko, Classical Mechanics, 3rd ed., Chapter 3.
  [ref: goldstein_classicalmechanics]
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace
open Set

namespace ClassicalMechanics.Kepler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-!
## A. Kepler invariants
-/

/-- Specific mechanical energy at displacement `x` and velocity `v`. -/
def specificEnergy (μ : ℝ) (x v : V) : ℝ := ‖v‖ ^ 2 / 2 - μ / ‖x‖

/-- The Laplace-Runge-Lenz vector at displacement `x` and velocity `v`. -/
def rungeLenz (μ : ℝ) (x v : V) : V :=
  (‖v‖ ^ 2 - μ / ‖x‖) • x - ⟪x, v⟫ • v

variable {μ t : ℝ} {x v : ℝ → V}

private lemma hasDerivAt_gravityTerm (hx : HasDerivAt x (v t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => μ / ‖x s‖) (-(μ / ‖x t‖ ^ 3) * ⟪x t, v t⟫) t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hr := hx.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  convert (hasDerivAt_const t μ).div hr hn using 1
  field_simp
  ring

/-- Specific energy has zero derivative under inverse-square acceleration. -/
lemma hasDerivAt_specificEnergy (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => specificEnergy μ (x s) (v s)) 0 t := by
  convert! (hv.norm_sq.div_const 2).sub (hasDerivAt_gravityTerm (μ := μ) hx hne) using 1
  rw [real_inner_smul_right, real_inner_comm (x t)]
  ring

/-- The Laplace-Runge-Lenz vector has zero derivative under inverse-square acceleration. -/
lemma hasDerivAt_rungeLenz (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => rungeLenz μ (x s) (v s)) 0 t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hc := hv.norm_sq.sub (hasDerivAt_gravityTerm (μ := μ) hx hne)
  convert! (hc.smul hx).sub ((hx.inner ℝ hv).smul hv) using 1
  simp only [Pi.sub_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (x t) (v t)]
  match_scalars <;> field_simp <;> ring

end ClassicalMechanics.Kepler
