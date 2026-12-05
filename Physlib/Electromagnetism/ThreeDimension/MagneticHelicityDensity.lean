/-
Copyright (c) 2026 Morgan Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Morgan Tang
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.Electromagnetism.ThreeDimension.Basic

/-!

# Magnetic helicity density in three dimensions

Defines the topological magnetic helicity density `h_m = ⟪A, B⟫` and computes its pointwise time
derivative for smooth potentials.

## i. Overview

This module defines the pointwise magnetic helicity density `h_m = ⟪A, B⟫` for a three-dimensional
electromagnetic potential in free space, and establishes its time derivative formula used in the
local magnetic helicity balance equation.

## ii. Key results

- `magneticHelicityDensity` : Pointwise magnetic helicity density `h_m = ⟪A, B⟫`.
- `deriv_magneticHelicityDensity` : Time derivative of `magneticHelicityDensity`.

## iii. Table of contents

- A. Magnetic helicity density
- B. Time derivative of the magnetic helicity density

## iv. References

- M. A. Berger, "Introduction to magnetic helicity", Plasma Phys. Control. Fusion 41 (1999) B167.

-/

@[expose] public section

namespace Electromagnetism
namespace ThreeDimension

open Time Space ElectromagneticPotential ContDiff

variable {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)

local notation "A" => V.vectorPotential 𝓕.c
local notation "B" => V.magneticField 𝓕.c

/-!

## A. Magnetic helicity density

-/

/-- Topological magnetic helicity density `h_m = ⟪A, B⟫`. -/
noncomputable def magneticHelicityDensity (t : Time) (x : Space 3) : ℝ :=
  inner ℝ (A t x) (B t x)

/-!

## B. Time derivative of the magnetic helicity density

-/

/-- Pointwise time derivative of the magnetic helicity density `h_m = ⟪A, B⟫`. -/
lemma deriv_magneticHelicityDensity (t : Time) (x : Space 3) (hV : ContDiff ℝ 2 V) :
    ∂ₜ (fun s => magneticHelicityDensity (𝓕 := 𝓕) V s x) t =
      inner ℝ (∂ₜ (fun s => A s x) t) (B t x) +
      inner ℝ (A t x) (∂ₜ (fun s => B s x) t) := by
  have hV_diff : Differentiable ℝ V := hV.differentiable (by simp)
  have hA_t : Differentiable ℝ (fun s => A s x) := by fun_prop
  have hB_t : Differentiable ℝ (fun s => B s x) := by fun_prop
  exact Time.deriv_inner (hA_t t) (hB_t t)

end ThreeDimension
end Electromagnetism
