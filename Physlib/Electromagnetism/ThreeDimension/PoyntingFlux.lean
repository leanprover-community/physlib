/-
Copyright (c) 2026 Morgan Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Morgan Tang
-/
module

public import Physlib.Electromagnetism.ThreeDimension.EnergyDensity
public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.SpaceAndTime.Space.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Poynting energy flux and Poynting's theorem in three dimensions

Defines the three-dimensional Poynting vector `S = (1 / μ₀) • (E × B)` and proves the local
electromagnetic energy conservation law (Poynting's theorem).

## i. Overview

Building on `Physlib.Electromagnetism.ThreeDimension.EnergyDensity` and
`Physlib.Electromagnetism.ThreeDimension.MaxwellEquations`, this module defines the Poynting
energy flux vector `S = (1 / μ₀) • (E × B)` and proves Poynting's theorem
`∂ₜ u_EM + ∇ ⬝ S = - ⟪J, E⟫` for smooth solutions of Maxwell's equations in free space.

## ii. Key results

- `poyntingFlux` : Poynting energy flux vector `S = (1 / μ₀) • (E × B)`.
- `poynting_conservation` : Pointwise 3D Poynting energy conservation from `IsExtrema`.

## iii. Table of contents

- A. Poynting energy flux
- B. Poynting's theorem

## iv. References

- J. D. Jackson, "Classical Electrodynamics", 3rd ed., Wiley (1999), Section 6.7.

-/

@[expose] public section

namespace Electromagnetism
namespace ThreeDimension

open Matrix Time Space ElectromagneticPotential ContDiff

variable {𝓕 : FreeSpace} (V : ElectromagneticPotential 3) (J₄ : LorentzCurrentDensity 3)

local notation "E" => V.electricField 𝓕.c
local notation "B" => V.magneticField 𝓕.c
local notation "J" => J₄.currentDensity 𝓕.c
local notation "μ₀" => 𝓕.μ₀

/-!

## A. Poynting energy flux

-/

/-- Poynting energy flux vector `S = (1 / μ₀) • (E × B)`. -/
noncomputable def poyntingFlux (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  (1 / μ₀) • (E t x ⨯ₑ₃ B t x)

/-!

## B. Poynting's theorem

-/

/-- Poynting's theorem in three spatial dimensions: `∂ₜ u_EM + ∇ ⬝ S = - ⟪J, E⟫`. -/
lemma poynting_conservation (t : Time) (x : Space 3)
    (h : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J₄) :
    ∂ₜ (fun s => energyDensity (𝓕 := 𝓕) V s x) t +
      (∇ ⬝ (poyntingFlux (𝓕 := 𝓕) V t)) x =
      - inner ℝ (J t x) (E t x) := by
  have hV2 : ContDiff ℝ (1 + 1) V := hV.of_le (by simp)
  have hE_cd : ContDiff ℝ 1 (E t) := by clear hJ; fun_prop
  have hB_cd : ContDiff ℝ 1 (B t) := by clear hJ; fun_prop
  have hE_x : Differentiable ℝ (E t) := hE_cd.differentiable (by simp)
  have hB_x : Differentiable ℝ (B t) := hB_cd.differentiable (by simp)
  have hdivS : (∇ ⬝ (poyntingFlux (𝓕 := 𝓕) V t)) x =
      (1 / μ₀) * (inner ℝ (B t x) ((∇ ⨯ E t) x) - inner ℝ (E t x) ((∇ ⨯ B t) x)) := by
    have hS_eq : poyntingFlux (𝓕 := 𝓕) V t = (1 / μ₀) • (fun y => E t y ⨯ₑ₃ B t y) := rfl
    have hcross_diff : Differentiable ℝ (fun y => E t y ⨯ₑ₃ B t y) :=
      (Space.contDiff_cross (n := 1) hE_cd hB_cd).differentiable (by simp)
    rw [hS_eq, Space.div_smul _ (1 / μ₀) hcross_diff, Pi.smul_apply, smul_eq_mul,
        Space.div_cross (E t) (B t) hE_x hB_x x]
  have hFar := faradayLaw (𝓕 := 𝓕) V t x hV
  have hAmp := ampereLaw (𝓕 := 𝓕) V J₄ t x h hV hJ
  rw [deriv_energyDensity (𝓕 := 𝓕) V t x (hV.of_le (by simp)), hdivS, hFar, hAmp,
      inner_neg_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_comm (B t x), real_inner_comm (E t x) (J t x),
      real_inner_comm (E t x) (∂ₜ (fun s => E s x) t)]
  have hμ : μ₀ ≠ 0 := 𝓕.μ₀_ne_zero
  field_simp
  ring

end ThreeDimension
end Electromagnetism
