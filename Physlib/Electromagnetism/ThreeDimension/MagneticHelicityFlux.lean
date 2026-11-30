/-
Copyright (c) 2026 Morgan Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Morgan Tang
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MagneticHelicityDensity
public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.SpaceAndTime.Space.CrossProduct
import Mathlib.Tactic.Ring

/-!

# Magnetic helicity flux and conservation law in three dimensions

Defines the magnetic helicity flux `J_m = φ • B + E × A` and proves the local magnetic helicity
balance and source-free null-field continuity equations.

## i. Overview

Building on `Physlib.Electromagnetism.ThreeDimension.MagneticHelicityDensity` and
`Physlib.Electromagnetism.ThreeDimension.MaxwellEquations`, this module defines the topological
magnetic helicity flux `J_m = φ • B + E × A` and proves the pointwise balance equation
`∂ₜ ⟪A, B⟫ + ∇ ⬝ (φ • B + E × A) = -2 ⟪E, B⟫`, together with its source-free specialization for
null fields (`⟪E, B⟫ = 0`).

## ii. Key results

- `magneticHelicityFlux` : Magnetic helicity flux `J_m = φ • B + E × A`.
- `magneticHelicity_conservation` : Pointwise 3D magnetic helicity balance equation.
- `nullField_magneticHelicity_conservation` : Source-free helicity continuity for null fields.

## iii. Table of contents

- A. Magnetic helicity flux
- B. Magnetic helicity balance and conservation

## iv. References

- M. A. Berger, "Introduction to magnetic helicity", Plasma Phys. Control. Fusion 41 (1999) B167.

-/

@[expose] public section

namespace Electromagnetism
namespace ThreeDimension

open Matrix Time Space ElectromagneticPotential ContDiff

variable {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)

local notation "φ" => V.scalarPotential 𝓕.c
local notation "A" => V.vectorPotential 𝓕.c
local notation "E" => V.electricField 𝓕.c
local notation "B" => V.magneticField 𝓕.c

/-!

## A. Magnetic helicity flux

-/

/-- Topological magnetic helicity flux `J_m = φ • B + E × A`. -/
noncomputable def magneticHelicityFlux (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  φ t x • B t x + (E t x ⨯ₑ₃ A t x)

/-!

## B. Magnetic helicity balance and conservation

-/

/-- Local balance law for magnetic helicity: `∂ₜ ⟪A, B⟫ + ∇ ⬝ (φ • B + E × A) = -2 ⟪E, B⟫`. -/
lemma magneticHelicity_conservation (t : Time) (x : Space 3)
    (hV : ContDiff ℝ ∞ V) :
    ∂ₜ (fun s => magneticHelicityDensity (𝓕 := 𝓕) V s x) t +
      (∇ ⬝ (magneticHelicityFlux (𝓕 := 𝓕) V t)) x =
      -2 * inner ℝ (E t x) (B t x) := by
  have hV2 : ContDiff ℝ (1 + 1) V := hV.of_le (by simp)
  have hφ_x : Differentiable ℝ (φ t) := by fun_prop
  have hA_cd : ContDiff ℝ 1 (A t) := by fun_prop
  have hE_cd : ContDiff ℝ 1 (E t) := by fun_prop
  have hB_cd : ContDiff ℝ 1 (B t) := by fun_prop
  have hA_x : Differentiable ℝ (A t) := hA_cd.differentiable (by simp)
  have hE_x : Differentiable ℝ (E t) := hE_cd.differentiable (by simp)
  have hB_x : Differentiable ℝ (B t) := hB_cd.differentiable (by simp)
  have hφB_diff : Differentiable ℝ (fun y => φ t y • B t y) := hφ_x.smul hB_x
  have hEA_diff : Differentiable ℝ (fun y => E t y ⨯ₑ₃ A t y) :=
    (Space.contDiff_cross (n := 1) hE_cd hA_cd).differentiable (by simp)
  have hdivJ : (∇ ⬝ (magneticHelicityFlux (𝓕 := 𝓕) V t)) x =
      (inner ℝ ((∇ (φ t)) x) (B t x) + φ t x * (∇ ⬝ (B t)) x) +
      (inner ℝ (A t x) ((∇ ⨯ E t) x) - inner ℝ (E t x) ((∇ ⨯ A t) x)) := by
    have hfl : magneticHelicityFlux (𝓕 := 𝓕) V t =
        (fun y => φ t y • B t y) + (fun y => E t y ⨯ₑ₃ A t y) := rfl
    rw [hfl, Space.div_add _ _ hφB_diff hEA_diff, Pi.add_apply,
        Space.div_fun_smul (φ t) (B t) hφ_x hB_x x,
        Space.div_cross (E t) (A t) hE_x hA_x x]
  have hB_def : B t x = (∇ ⨯ A t) x :=
    congrFun (congrFun (magneticField_eq_3D 𝓕.c V) t) x
  have hGaussB : (∇ ⬝ B t) x = 0 := gaussLawMagnetic (𝓕 := 𝓕) V t x hV
  have hFar : (∇ ⨯ E t) x = - ∂ₜ (fun s => B s x) t := faradayLaw (𝓕 := 𝓕) V t x hV
  have hdA_eq : ∂ₜ (fun s => A s x) t = - E t x - (∇ (φ t)) x :=
    time_deriv_vectorPotential_eq_electricField V t x
  rw [deriv_magneticHelicityDensity (𝓕 := 𝓕) V t x (hV.of_le (by simp)), hdivJ, hGaussB, hFar,
      ← hB_def, hdA_eq, inner_sub_left, inner_neg_left, inner_neg_right]
  ring

/-- Source-free continuity equation for magnetic helicity in any null field (`⟪E, B⟫ = 0`). -/
lemma nullField_magneticHelicity_conservation (t : Time) (x : Space 3)
    (hV : ContDiff ℝ ∞ V) (horth : inner ℝ (E t x) (B t x) = 0) :
    ∂ₜ (fun s => magneticHelicityDensity (𝓕 := 𝓕) V s x) t +
      (∇ ⬝ (magneticHelicityFlux (𝓕 := 𝓕) V t)) x = 0 := by
  rw [magneticHelicity_conservation (𝓕 := 𝓕) V t x hV, horth, mul_zero]

end ThreeDimension
end Electromagnetism
