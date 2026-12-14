/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.TwoFieldAction

/-!
# Mass conventions for constant turns

Relate the coefficient of the entropy potential to the mass in the momentum equations.

## i. Overview

Use Hubble units and z = −kτ. The derivative mixing shifts the adiabatic
velocity u to p = u + ℓσ/z. Completing the square adds ℓ² to the bare
mass squared. Keeping the bare coefficient fixed therefore traces a curve
in the space of effective masses and turns.

## ii. Key results

- `density_eq` expands the action in the original velocities.
- `velocities_of_euler` recovers both unshifted acceleration equations.

## iii. Table of contents

- A. Parameters
- B. Action and equations

## iv. References

- Huenupi et al., [Pushing the Primordial Frontier: Exact Linear Solutions in Multifield
  Inflation](https://arxiv.org/pdf/2606.18248v3#page=2), Eqs. (2)–(7). [ref: huenupi2026]
-/

open Complex QFT.Quadratic
@[expose] public noncomputable section
namespace Cosmology.Inflation

/-!
## A. Parameters
-/

/-- Real parameters of two canonically normalized fields with unit sound speeds. -/
structure ConstantTurn where
  /-- Entropy mass squared μ²/H² in the completed square convention. -/
  effectiveMassSquared : ℝ
  /-- Signed dimensionless mixing ℓ in the shifted velocity. -/
  turn : ℝ

namespace ConstantTurn

/-- Coefficient of the entropy mass term before completing the square. -/
def bareMassSquared (M : ConstantTurn) : ℝ := M.effectiveMassSquared - M.turn^2

/-- Vary the turn with the potential in the expanded action held fixed. -/
def ofBare (b ℓ : ℝ) : ConstantTurn := ⟨b + ℓ^2, ℓ⟩

@[simp] lemma bareMassSquared_ofBare (b ℓ : ℝ) : (ofBare b ℓ).bareMassSquared = b :=
  add_sub_cancel_right _ _

/-- Oscillatory entropy branch, excluding the degenerate index zero. -/
def Principal (M : ConstantTurn) : Prop := 9 / 4 < M.effectiveMassSquared

/-!
## B. Action and equations
-/

/-- Quadratic action in increasing z with the common normalization removed. -/
def action (M : ConstantTurn) : Action (Fin 2) := TwoField.action M.effectiveMassSquared M.turn

/-- Before the velocity shift, the potential contains the bare mass squared. -/
lemma density_eq (M : ConstantTurn) (q σ u v : ℂ) (z : ℝ) :
    density M.action z ![q, σ] ![u, v] =
      (u^2 + v^2 + 2 * M.turn / (z : ℂ) * u * σ - q^2 -
        (1 + M.bareMassSquared / (z : ℂ)^2) * σ^2) / (2 * (z : ℂ)^2) := by
  rw [action, TwoField.density_eq, bareMassSquared]
  push_cast
  simp only [div_eq_mul_inv]
  ring

open TwoField (Wave coordinates velocities)

/-- On shell the velocity equations contain the bare mass and the signed
sources −ℓσ′/z + 3ℓσ/z² and ℓq′/z. The shift works also at zero mixing. -/
lemma velocities_of_euler (M : ConstantTurn) {q σ p v : Wave}
    (h : ∀ z : ℝ, 0 < z →
      Euler M.action (coordinates q σ) (velocities M.turn σ p v) z) :
    ∃ u w : Wave, ∀ z : ℝ, 0 < z →
      HasDerivAt q (u z) z ∧ HasDerivAt σ (w z) z ∧
      HasDerivAt u (2 / (z : ℂ) * u z - q z - M.turn / (z : ℂ) * w z +
        3 * M.turn / (z : ℂ)^2 * σ z) z ∧
      HasDerivAt w (2 / (z : ℂ) * w z - (1 + M.bareMassSquared / (z : ℂ)^2) * σ z +
        M.turn / (z : ℂ) * u z) z := by
  obtain ⟨P, V, d⟩ := (TwoField.solves_iff M.effectiveMassSquared M.turn q σ).mpr ⟨p, v, h⟩
  refine ⟨fun z => P z - M.turn / (z : ℂ) * σ z, V, fun z hz => ?_⟩
  obtain ⟨dq, dp, ds, dv⟩ := d z hz
  have hn := ofReal_ne_zero.mpr hz.ne'
  have du := dp.sub (((hasDerivAt_const z (M.turn : ℂ)).div
    (hasDerivAt_id' z).ofReal_comp hn).mul ds)
  refine ⟨dq, ds, du.congr_deriv ?_, dv.congr_deriv ?_⟩
  · simp only [ofReal_one, Pi.div_apply]
    field_simp
    ring
  · rw [bareMassSquared]
    push_cast
    field_simp
    ring

end ConstantTurn
end Cosmology.Inflation
