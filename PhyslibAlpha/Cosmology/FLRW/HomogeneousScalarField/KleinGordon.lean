/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import PhyslibAlpha.Cosmology.FLRW.HomogeneousScalarField.Basic
/-!

# The Klein-Gordon equation of a homogeneous scalar field

## i. Overview

A homogeneous scalar field in an expanding universe obeys the Klein-Gordon equation
`φ̈ + 3 H φ̇ + V'(φ) = 0`. It is the equation of a ball rolling in the potential `V`, with the
expansion of the universe acting as a friction term `3 H φ̇`. Slow-roll inflation is the regime in
which this friction balances the force `-V'(φ)`.

If the scalar field is the only matter in the universe, its equation of motion is not an extra
assumption. It is the continuity equation of the cosmic fluid, multiplied by `c² / φ̇`, and so it
follows from the Friedmann equations at any time at which the field is moving.

## ii. Key results

- `HomogeneousScalarField.KleinGordonEquation`: the equation of motion `φ̈ + 3 H φ̇ + V'(φ) = 0`.
- `HomogeneousScalarField.continuityEquation_iff_kleinGordonEquation`: it is equivalent to the
  continuity equation where `φ̇ ≠ 0`.
- `HomogeneousScalarField.kleinGordonEquation_of_friedmannSolution`: in a universe filled with the
  scalar field alone it follows from the Friedmann equations where `φ̇ ≠ 0`.

## iii. Table of contents

- A. The Klein-Gordon equation
- B. The continuity equation and the Friedmann equations

## iv. References

* D. Tong, Lectures on Cosmology, Section 1.5.3 (The Inflaton Field), pages 71-74,
  https://davidtong.org/pdfs/teaching/cosmology/cosmo.pdf#page=77 [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology.HomogeneousScalarField

open Real Time FLRW.FriedmannEquation

variable {S : HomogeneousScalarField} {c : SpeedOfLight}

/-!

## A. The Klein-Gordon equation

-/

variable (S) in
/-- The Klein-Gordon equation `φ̈ + 3 H φ̇ + V'(φ) = 0` at an instant, for a homogeneous scalar
  field in an FLRW universe with the given scale factor. The term `3 H φ̇` is the Hubble friction:
  the expansion of the universe slows the rolling of the field. -/
def KleinGordonEquation (a : Time → ℝ) (t : Time) : Prop :=
  ∂ₜ (∂ₜ S.φ) t + 3 * hubbleConstant a t * ∂ₜ S.φ t + _root_.deriv S.V (S.φ t) = 0

/-!

## B. The continuity equation and the Friedmann equations

-/

/-- The rate of change of the density of a homogeneous scalar field,
  `∂ₜ ρ = φ̇ (φ̈ + V'(φ)) / c²`. -/
lemma hasDerivAt_density {t : Time} (hφ : DifferentiableAt ℝ S.φ t)
    (hφ' : DifferentiableAt ℝ (∂ₜ S.φ) t) (hV : DifferentiableAt ℝ S.V (S.φ t)) :
    HasDerivAt (fun τ : ℝ => (S.toCosmicFluid c).ρ ⟨τ⟩)
      (∂ₜ S.φ t * (∂ₜ (∂ₜ S.φ) t + _root_.deriv S.V (S.φ t)) / (c : ℝ) ^ 2) t.val := by
  have h1 := hasDerivAt_mk_of_differentiableAt hφ
  have h2 := hasDerivAt_mk_of_differentiableAt hφ'
  have h3 : HasDerivAt (fun τ : ℝ => S.V (S.φ ⟨τ⟩)) (_root_.deriv S.V (S.φ t) * ∂ₜ S.φ t) t.val :=
    HasDerivAt.comp (h₂ := S.V) t.val hV.hasDerivAt h1
  refine ((((h2.pow 2).div_const 2).add h3).div_const ((c : ℝ) ^ 2)).congr_deriv ?_
  norm_num
  ring

/-- For a homogeneous scalar field the continuity equation is the Klein-Gordon equation multiplied
  by `φ̇ / c²`, so the two are equivalent at any time at which the field is moving. At a turning
  point `φ̇ = 0` the continuity equation is trivial and the Klein-Gordon equation says more. -/
lemma continuityEquation_iff_kleinGordonEquation {a : Time → ℝ} {t : Time}
    (hφ : DifferentiableAt ℝ S.φ t) (hφ' : DifferentiableAt ℝ (∂ₜ S.φ) t)
    (hV : DifferentiableAt ℝ S.V (S.φ t)) (h0 : ∂ₜ S.φ t ≠ 0) :
    ContinuityEquation a (S.toCosmicFluid c).ρ (S.toCosmicFluid c).p c t ↔
      S.KleinGordonEquation a t := by
  have hc := c.val_ne_zero
  rw [ContinuityEquation, KleinGordonEquation, density_add_pressure,
    deriv_eq_of_hasDerivAt (hasDerivAt_density hφ hφ' hV)]
  have key : ∂ₜ S.φ t * (∂ₜ (∂ₜ S.φ) t + _root_.deriv S.V (S.φ t)) / (c : ℝ) ^ 2 +
      3 * hubbleConstant a t * (∂ₜ S.φ t ^ 2 / (c : ℝ) ^ 2) = ∂ₜ S.φ t / (c : ℝ) ^ 2 *
      (∂ₜ (∂ₜ S.φ) t + 3 * hubbleConstant a t * ∂ₜ S.φ t + _root_.deriv S.V (S.φ t)) := by
    ring
  rw [key, mul_eq_zero, or_iff_right (div_ne_zero h0 (pow_ne_zero 2 hc))]

/-- In a universe filled with a homogeneous scalar field alone the Friedmann equations imply the
  Klein-Gordon equation, at any time at which the field is moving. -/
lemma kleinGordonEquation_of_friedmannSolution {U : FLRW} {Λ G : ℝ}
    (h : U.FriedmannSolution (S.toCosmicFluid c) Λ G c) (hG : G ≠ 0) {t : Time} (ht : t ∈ U.I)
    (hφ : DifferentiableAt ℝ S.φ t) (hφ' : DifferentiableAt ℝ (∂ₜ S.φ) t)
    (hV : DifferentiableAt ℝ S.V (S.φ t)) (h0 : ∂ₜ S.φ t ≠ 0) :
    S.KleinGordonEquation U.a t := by
  refine (continuityEquation_iff_kleinGordonEquation hφ hφ' hV h0).mp
    (h.continuityEquation hG ht ?_)
  rw [funext (S.toCosmicFluid_ρ c)]
  fun_prop

end Cosmology.HomogeneousScalarField
