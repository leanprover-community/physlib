/-
Copyright (c) 2026 Morgan Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Morgan Tang
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.SpaceAndTime.Space.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Conservation laws in three-dimensional electromagnetism

Local energy (Poynting) and topological magnetic helicity conservation laws for smooth
three-dimensional electromagnetic potentials.

## i. Overview

This module derives the two local conservation laws of three-dimensional classical
electromagnetism directly from `Physlib.Electromagnetism.ThreeDimension.MaxwellEquations`:

1. Poynting's theorem: `∂ₜ u_EM + ∇ ⬝ S = - ⟪J, E⟫`, where
   `u_EM = (ε₀ / 2) ⟪E, E⟫ + (1 / (2 μ₀)) ⟪B, B⟫` and `S = (1 / μ₀) • (E × B)`.
2. Magnetic helicity balance: `∂ₜ ⟪A, B⟫ + ∇ ⬝ (φ • B + E × A) = -2 ⟪E, B⟫`, reducing to
   exact source-free helicity continuity whenever the field is null (`⟪E, B⟫ = 0`).

## ii. Key results

- `energyDensity` and `poyntingFlux` : Electromagnetic energy density and Poynting vector.
- `magneticHelicityDensity` and `magneticHelicityFlux` : Magnetic helicity density and flux.
- `poynting_conservation` : Pointwise 3D Poynting energy conservation from `IsExtrema`.
- `magneticHelicity_conservation` : Pointwise 3D magnetic helicity balance equation.
- `nullField_magneticHelicity_conservation` : Source-free helicity continuity for null fields.

## iii. Table of contents

- A. Regularity helpers for smooth potentials
- B. Energy and helicity densities and fluxes
- C. Poynting energy conservation
- D. Magnetic helicity conservation

## iv. References

- J. D. Jackson, "Classical Electrodynamics", 3rd ed., Wiley (1999), Section 6.7.
- M. A. Berger, "Introduction to magnetic helicity", Plasma Phys. Control. Fusion 41 (1999) B167.

-/

@[expose] public section

namespace Electromagnetism
namespace ThreeDimension

open Matrix Time Space ElectromagneticPotential ContDiff

/-!

## A. Regularity helpers for smooth potentials

-/

private lemma contDiff_electricField_space {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (hV : ContDiff ℝ ∞ V) (t : Time) :
    ContDiff ℝ 1 (V.electricField 𝓕.c t) := by
  rw [@contDiff_euclidean]
  intro i
  exact electricField_apply_contDiff_space (hV.of_le (by simp)) t

open TensorSpecies Tensor in
private lemma contDiff_magneticField_space {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (hV : ContDiff ℝ ∞ V) (t : Time) :
    ContDiff ℝ 1 (V.magneticField 𝓕.c t) := by
  rw [@contDiff_euclidean]
  intro i
  have h1 : (fun x : Space 3 => V.magneticField 𝓕.c t x i) =
      fun x : Space 3 =>
        - toScalar
            {V.toFieldStrength ((SpaceTime.toTimeAndSpace 𝓕.c).symm (t, x)) |
              [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ := by
    funext x
    exact magneticField_coord_eq_toFieldStrength_eval V t x (hV.differentiable (by simp))
  change ContDiff ℝ 1 (fun x : Space 3 => V.magneticField 𝓕.c t x i)
  rw [h1]
  have hts : ContDiff ℝ 1 (fun x : Space 3 => (SpaceTime.toTimeAndSpace 𝓕.c).symm (t, x)) :=
    (SpaceTime.toTimeAndSpace 𝓕.c).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact ContDiff.neg ((toFieldStrength_eval_contDiff (n := 1) (hV.of_le (by simp))).comp hts)

private lemma differentiable_electricField_time {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (hV : ContDiff ℝ ∞ V) (x : Space 3) :
    Differentiable ℝ (fun s => V.electricField 𝓕.c s x) :=
  electricField_differentiable_time (hV.of_le (by simp)) x

open TensorSpecies Tensor in
private lemma differentiable_magneticField_time {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (hV : ContDiff ℝ ∞ V) (x : Space 3) :
    Differentiable ℝ (fun s => V.magneticField 𝓕.c s x) := by
  have hcd : ContDiff ℝ 1 (fun s : Time => V.magneticField 𝓕.c s x) := by
    rw [@contDiff_euclidean]
    intro i
    have h1 : (fun s : Time => V.magneticField 𝓕.c s x i) =
        fun s : Time =>
          - toScalar
              {V.toFieldStrength ((SpaceTime.toTimeAndSpace 𝓕.c).symm (s, x)) |
                [Sum.inr (i + 1)] [Sum.inr (i + 2)]}ᵀ := by
      funext s
      exact magneticField_coord_eq_toFieldStrength_eval V s x (hV.differentiable (by simp))
    change ContDiff ℝ 1 (fun s : Time => V.magneticField 𝓕.c s x i)
    rw [h1]
    have hts : ContDiff ℝ 1 (fun s : Time => (SpaceTime.toTimeAndSpace 𝓕.c).symm (s, x)) :=
      (SpaceTime.toTimeAndSpace 𝓕.c).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
    exact ContDiff.neg ((toFieldStrength_eval_contDiff (n := 1) (hV.of_le (by simp))).comp hts)
  exact hcd.differentiable (by simp)

/-!

## B. Energy and helicity densities and fluxes

-/

variable {𝓕 : FreeSpace} (V : ElectromagneticPotential 3) (J₄ : LorentzCurrentDensity 3)

local notation "φ" => V.scalarPotential 𝓕.c
local notation "A" => V.vectorPotential 𝓕.c
local notation "E" => V.electricField 𝓕.c
local notation "B" => V.magneticField 𝓕.c
local notation "J" => J₄.currentDensity 𝓕.c
local notation "ε₀" => 𝓕.ε₀
local notation "μ₀" => 𝓕.μ₀

/-- Electromagnetic energy density `u_EM = (ε₀ / 2) ⟪E, E⟫ + (1 / (2 μ₀)) ⟪B, B⟫`. -/
noncomputable def energyDensity (t : Time) (x : Space 3) : ℝ :=
  (ε₀ / 2) * inner ℝ (E t x) (E t x) + (1 / (2 * μ₀)) * inner ℝ (B t x) (B t x)

/-- Poynting energy flux vector `S = (1 / μ₀) • (E × B)`. -/
noncomputable def poyntingFlux (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  (1 / μ₀) • (E t x ⨯ₑ₃ B t x)

/-- Topological magnetic helicity density `h_m = ⟪A, B⟫`. -/
noncomputable def magneticHelicityDensity (t : Time) (x : Space 3) : ℝ :=
  inner ℝ (A t x) (B t x)

/-- Topological magnetic helicity flux `J_m = φ • B + E × A`. -/
noncomputable def magneticHelicityFlux (t : Time) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  φ t x • B t x + (E t x ⨯ₑ₃ A t x)

/-!

## C. Poynting energy conservation

-/

private lemma deriv_energyDensity (t : Time) (x : Space 3) (hV : ContDiff ℝ ∞ V) :
    ∂ₜ (fun s => energyDensity (𝓕 := 𝓕) V s x) t =
      ε₀ * inner ℝ (∂ₜ (fun s => E s x) t) (E t x) +
      (1 / μ₀) * inner ℝ (∂ₜ (fun s => B s x) t) (B t x) := by
  have hE_t := differentiable_electricField_time (𝓕 := 𝓕) V hV x
  have hB_t := differentiable_magneticField_time (𝓕 := 𝓕) V hV x
  have hEE_t : DifferentiableAt ℝ (fun s => inner ℝ (E s x) (E s x)) t :=
    (hE_t t).inner ℝ (hE_t t)
  have hBB_t : DifferentiableAt ℝ (fun s => inner ℝ (B s x) (B s x)) t :=
    (hB_t t).inner ℝ (hB_t t)
  unfold energyDensity
  rw [Time.deriv_add
      (fun s => (ε₀ / 2) * inner ℝ (E s x) (E s x))
      (fun s => (1 / (2 * μ₀)) * inner ℝ (B s x) (B s x))
      (hEE_t.const_mul _) (hBB_t.const_mul _)]
  have h1 : ∂ₜ (fun s => (ε₀ / 2) * inner ℝ (E s x) (E s x)) t =
      (ε₀ / 2) * ∂ₜ (fun s => inner ℝ (E s x) (E s x)) t := by
    simpa [mul_comm] using
      Time.deriv_mul_const (fun s => inner ℝ (E s x) (E s x)) (ε₀ / 2) hEE_t
  have h2 : ∂ₜ (fun s => (1 / (2 * μ₀)) * inner ℝ (B s x) (B s x)) t =
      (1 / (2 * μ₀)) * ∂ₜ (fun s => inner ℝ (B s x) (B s x)) t := by
    simpa [mul_comm] using
      Time.deriv_mul_const (fun s => inner ℝ (B s x) (B s x)) (1 / (2 * μ₀)) hBB_t
  rw [h1, h2, Time.deriv_inner (hE_t t) (hE_t t), Time.deriv_inner (hB_t t) (hB_t t),
      real_inner_comm (E t x), real_inner_comm (B t x)]
  have hμ : μ₀ ≠ 0 := 𝓕.μ₀_ne_zero
  field_simp
  ring

/-- Poynting's theorem in three spatial dimensions: `∂ₜ u_EM + ∇ ⬝ S = - ⟪J, E⟫`. -/
lemma poynting_conservation (t : Time) (x : Space 3)
    (h : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J₄) :
    ∂ₜ (fun s => energyDensity (𝓕 := 𝓕) V s x) t +
      (∇ ⬝ (poyntingFlux (𝓕 := 𝓕) V t)) x =
      - inner ℝ (J t x) (E t x) := by
  have hE_cd := contDiff_electricField_space (𝓕 := 𝓕) V hV t
  have hB_cd := contDiff_magneticField_space (𝓕 := 𝓕) V hV t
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
  rw [deriv_energyDensity (𝓕 := 𝓕) V t x hV, hdivS, hFar, hAmp,
      inner_neg_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_comm (B t x), real_inner_comm (E t x) (J t x),
      real_inner_comm (E t x) (∂ₜ (fun s => E s x) t)]
  have hμ : μ₀ ≠ 0 := 𝓕.μ₀_ne_zero
  field_simp
  ring

/-!

## D. Magnetic helicity conservation

-/

/-- Local balance law for magnetic helicity: `∂ₜ ⟪A, B⟫ + ∇ ⬝ (φ • B + E × A) = -2 ⟪E, B⟫`. -/
lemma magneticHelicity_conservation (t : Time) (x : Space 3)
    (hV : ContDiff ℝ ∞ V) :
    ∂ₜ (fun s => magneticHelicityDensity (𝓕 := 𝓕) V s x) t +
      (∇ ⬝ (magneticHelicityFlux (𝓕 := 𝓕) V t)) x =
      -2 * inner ℝ (E t x) (B t x) := by
  have hA_t : Differentiable ℝ (fun s => A s x) := by fun_prop
  have hB_t := differentiable_magneticField_time (𝓕 := 𝓕) V hV x
  have hφ_x : Differentiable ℝ (φ t) := by fun_prop
  have hA_cd : ContDiff ℝ ∞ (A t) := by fun_prop
  have hE_cd := contDiff_electricField_space (𝓕 := 𝓕) V hV t
  have hB_cd := contDiff_magneticField_space (𝓕 := 𝓕) V hV t
  have hA_x : Differentiable ℝ (A t) := hA_cd.differentiable (by simp)
  have hE_x : Differentiable ℝ (E t) := hE_cd.differentiable (by simp)
  have hB_x : Differentiable ℝ (B t) := hB_cd.differentiable (by simp)
  have hφB_diff : Differentiable ℝ (fun y => φ t y • B t y) := hφ_x.smul hB_x
  have hEA_diff : Differentiable ℝ (fun y => E t y ⨯ₑ₃ A t y) :=
    (Space.contDiff_cross (n := 1) hE_cd (hA_cd.of_le (by simp))).differentiable (by simp)
  have hdh : ∂ₜ (fun s => magneticHelicityDensity (𝓕 := 𝓕) V s x) t =
      inner ℝ (∂ₜ (fun s => A s x) t) (B t x) + inner ℝ (A t x) (∂ₜ (fun s => B s x) t) :=
    Time.deriv_inner (hA_t t) (hB_t t)
  have hdivJ : (∇ ⬝ (magneticHelicityFlux (𝓕 := 𝓕) V t)) x =
      (inner ℝ ((∇ (φ t)) x) (B t x) + φ t x * (∇ ⬝ (B t)) x) +
      (inner ℝ (A t x) ((∇ ⨯ E t) x) - inner ℝ (E t x) ((∇ ⨯ A t) x)) := by
    have hfl : magneticHelicityFlux (𝓕 := 𝓕) V t =
        (fun y => φ t y • B t y) + (fun y => E t y ⨯ₑ₃ A t y) := rfl
    rw [hfl, Space.div_add _ _ hφB_diff hEA_diff, Pi.add_apply,
        Space.div_fun_smul (φ t) (B t) hφ_x hB_x x,
        Space.div_cross (E t) (A t) hE_x hA_x x]
  have hE_def : E t x = - (∇ (φ t)) x - ∂ₜ (fun s => A s x) t :=
    congrFun (congrFun (electricField_eq_3D 𝓕.c V) t) x
  have hB_def : B t x = (∇ ⨯ A t) x :=
    congrFun (congrFun (magneticField_eq_3D 𝓕.c V) t) x
  have hGaussB : (∇ ⬝ B t) x = 0 := gaussLawMagnetic (𝓕 := 𝓕) V t x hV
  have hFar : (∇ ⨯ E t) x = - ∂ₜ (fun s => B s x) t := faradayLaw (𝓕 := 𝓕) V t x hV
  have hdA_eq : ∂ₜ (fun s => A s x) t = - (∇ (φ t)) x - E t x := by
    have := congrArg (fun v => - (∇ (φ t)) x - v) hE_def
    simpa [sub_eq_add_neg, add_assoc] using this.symm
  rw [hdh, hdivJ, hGaussB, hFar, ← hB_def, hdA_eq,
      inner_sub_left, inner_neg_left, inner_neg_right]
  ring

/-- Source-free continuity equation for magnetic helicity in any null field (`⟪E, B⟫ = 0`). -/
lemma nullField_magneticHelicity_conservation (t : Time) (x : Space 3)
    (hV : ContDiff ℝ ∞ V) (horth : inner ℝ (E t x) (B t x) = 0) :
    ∂ₜ (fun s => magneticHelicityDensity (𝓕 := 𝓕) V s x) t +
      (∇ ⬝ (magneticHelicityFlux (𝓕 := 𝓕) V t)) x = 0 := by
  rw [magneticHelicity_conservation (𝓕 := 𝓕) V t x hV, horth, mul_zero]

end ThreeDimension
end Electromagnetism
