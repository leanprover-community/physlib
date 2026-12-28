/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.Cosmology.FLRW.MatterContent
/-!

# The Chevallier-Polarski-Linder equation of state

## i. Overview

The Chevallier-Polarski-Linder parametrization is a two-parameter model of dynamical dark
energy, in which the equation-of-state parameter is linear in the scale factor,
`w = w₀ + wₐ (1 - a / a₀)`. Here `a₀` is a reference value of the scale factor, usually its value
today, so that `w = w₀` today and `w → w₀ + wₐ` at early times. With `wₐ = 0` it is a constant
equation of state, `w₀ = -1` being vacuum energy.

Under the continuity equation of `Physlib.Cosmology.FLRW.MatterContent` the density of such a
fluid has a closed form: a power law in the scale factor, with the early-time parameter
`w₀ + wₐ`, times an exponential in the scale factor.

## ii. Key results

- `EquationOfStateParameter.chevallierPolarskiLinder`: the equation-of-state parameter
  `w = w₀ + wₐ (1 - a / a₀)`.
- `EquationOfStateParameter.chevallierPolarskiLinder_zero`: with `wₐ = 0` it is the constant
  parameter `w₀`.
- `density_eq_of_chevallierPolarskiLinder`: the density
  `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w₀+wₐ)) exp(3 wₐ (a t - a t₀) / a₀)`.

## iii. Table of contents

- A. The equation-of-state parameter
- B. The density

## iv. References

* M. Chevallier and D. Polarski, Accelerating Universes with Scaling Dark Matter, Int. J. Mod.
  Phys. D 10 (2001) 213, https://arxiv.org/abs/gr-qc/0009008 [ref: chevallier_polarski_2001]
* E. V. Linder, Exploring the Expansion History of the Universe, Phys. Rev. Lett. 90 (2003)
  091301, https://arxiv.org/abs/astro-ph/0208512 [ref: linder_2003]

-/

@[expose] public section

namespace Cosmology

open Real Time

/-!

## A. The equation-of-state parameter

-/

namespace EquationOfStateParameter

/-- The Chevallier-Polarski-Linder equation-of-state parameter `w = w₀ + wₐ (1 - a / a₀)`,
  linear in the scale factor `a`, with `a₀` a reference value of the scale factor. -/
noncomputable def chevallierPolarskiLinder (w₀ wₐ a₀ : ℝ) (a : Time → ℝ) :
    EquationOfStateParameter :=
  ⟨fun t => w₀ + wₐ * (1 - a t / a₀)⟩

/-- The value of the Chevallier-Polarski-Linder equation-of-state parameter at the time `t` is
  `w₀ + wₐ (1 - a t / a₀)`. -/
lemma chevallierPolarskiLinder_apply (w₀ wₐ a₀ : ℝ) (a : Time → ℝ) (t : Time) :
    chevallierPolarskiLinder w₀ wₐ a₀ a t = w₀ + wₐ * (1 - a t / a₀) := rfl

/-- At the reference time, when `a` equals the reference value `a₀ = a(t₀)`, the
  Chevallier-Polarski-Linder equation-of-state parameter is `w₀`. -/
lemma chevallierPolarskiLinder_self {w₀ wₐ : ℝ} {a : Time → ℝ} {t₀ : Time} (ha : a t₀ ≠ 0) :
    chevallierPolarskiLinder w₀ wₐ (a t₀) a t₀ = w₀ := by
  simp [chevallierPolarskiLinder_apply, div_self ha]

/-- With `wₐ = 0`, the Chevallier-Polarski-Linder equation-of-state parameter is the constant
  parameter `w₀`, a barotropic equation of state. -/
@[simp]
lemma chevallierPolarskiLinder_zero (w₀ a₀ : ℝ) (a : Time → ℝ) :
    chevallierPolarskiLinder w₀ 0 a₀ a = const w₀ := by
  ext t
  simp [chevallierPolarskiLinder_apply]

end EquationOfStateParameter

/-!

## B. The density

-/

namespace FLRW.FriedmannEquation

open EquationOfStateParameter

/-- The function `(1 + w₀ + wₐ) log a - wₐ a / a₀` of time is an antiderivative of `(1 + w) H`,
  with `w` the Chevallier-Polarski-Linder equation-of-state parameter and `H` the Hubble
  parameter. -/
lemma deriv_log_sub_eq_chevallierPolarskiLinder_mul_hubbleConstant {a : Time → ℝ}
    {w₀ wₐ a₀ : ℝ} {t : Time} (ha : DifferentiableAt ℝ a t) (haz : a t ≠ 0) :
    ∂ₜ (fun s => (1 + w₀ + wₐ) * Real.log (a s) - wₐ * a s / a₀) t =
      (1 + chevallierPolarskiLinder w₀ wₐ a₀ a t) * hubbleConstant a t := by
  have hA := hasDerivAt_mk_of_differentiableAt ha
  have hF := ((HasDerivAt.log hA haz).const_mul (1 + w₀ + wₐ)).sub
    ((hA.const_mul wₐ).div_const a₀)
  rw [deriv_eq_of_hasDerivAt hF, chevallierPolarskiLinder_apply, hubbleConstant]
  field_simp
  ring

/-- The density of a Chevallier-Polarski-Linder fluid on an open interval `S` of time on which
  `a > 0`: under its continuity equation,
  `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w₀+wₐ)) exp(3 wₐ (a t - a t₀) / a₀)`. The density dilutes as a
  power law with the early-time parameter `w₀ + wₐ`, corrected by the exponential factor as `w`
  evolves towards `w₀`. -/
lemma density_eq_of_chevallierPolarskiLinder {a : Time → ℝ} {F : CosmicFluid} {w₀ wₐ a₀ : ℝ}
    {c : SpeedOfLight} {S : Set Time} (hS : IsOpen S) (hS' : IsPreconnected S)
    (ha_diff : DifferentiableOn ℝ a S)
    (hdρ : DifferentiableOn ℝ F.ρ S) (hapos : ∀ s ∈ S, 0 < a s)
    (hp : F.EquationOfState (chevallierPolarskiLinder w₀ wₐ a₀ a) c)
    (hC : ∀ s ∈ S, ContinuityEquation a F.ρ F.p c s) {t t₀ : Time} (ht : t ∈ S) (ht₀ : t₀ ∈ S) :
    F.ρ t = F.ρ t₀ * (a t / a t₀) ^ (-(3 * (1 + w₀ + wₐ))) *
      Real.exp (3 * wₐ * (a t - a t₀) / a₀) := by
  have hdf : DifferentiableOn ℝ
      (fun s => (1 + w₀ + wₐ) * Real.log (a s) - wₐ * a s / a₀) S := fun s hs => by
    have h := ha_diff.differentiableAt (hS.mem_nhds hs)
    have := h.log (hapos s hs).ne'
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  rw [density_eq_of_continuityEquation_eos hS hS' hdρ hdf
    (fun s hs => deriv_log_sub_eq_chevallierPolarskiLinder_mul_hubbleConstant
      (ha_diff.differentiableAt (hS.mem_nhds hs)) (hapos s hs).ne') hp hC ht ht₀,
    Real.rpow_def_of_pos (div_pos (hapos t ht) (hapos t₀ ht₀)),
    Real.log_div (hapos t ht).ne' (hapos t₀ ht₀).ne', mul_assoc, ← Real.exp_add]
  congr 2
  ring

end FLRW.FriedmannEquation

end Cosmology
