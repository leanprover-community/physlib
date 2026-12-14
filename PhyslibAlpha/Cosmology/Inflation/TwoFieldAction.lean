/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import PhyslibAlpha.Cosmology.Inflation.TwoField
public import PhyslibAlpha.QFT.Quadratic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The constant-turn quadratic action

Derive the mixed scalar equations without expanding the coupling.

## i. Overview

In z = −kτ, absorb a common real prefactor and complete the square in
q′ + ℓσ/z. The parameter m is the effective mass squared in the first-order
system. The bare σ² coefficient contains m − ℓ².

## ii. Key results

- `density_eq` displays the action with the shifted velocity.
- `solves_iff` identifies its Euler trajectories with the coupled system.
- `external_of_action` transports the equations to a contracted external leg.

## iii. Table of contents

- A. The constant-turn density
- B. Momentum equations
- C. Mixed external legs

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong
  Mixing](https://arxiv.org/html/2607.14891v2#S2), Sec. 2. [ref: wang2026]
-/

open Complex QFT.Quadratic
@[expose] public noncomputable section
namespace Cosmology.Inflation.TwoField

/-!
## A. The constant-turn density
-/

/-- Dimensionless constant-turn action, up to an overall constant. -/
def action (m ℓ : ℂ) : Action (Fin 2) where
  K := fun z i j => if i = j then 1 / (z:ℂ)^2 else 0
  B := fun z i j => if i = 0 ∧ j = 1 then ℓ / z / (z:ℂ)^2 else 0
  Ω := fun z i j => if i = j then
    (if i = 0 then 1 else 1 + (m - ℓ^2) / (z:ℂ)^2) / (z:ℂ)^2 else 0
  kin := by intro z i j; simp [eq_comm]
  pot := by intro z i j; by_cases h : i = j <;> simp [h, Ne.symm]

lemma density_eq (m ℓ q σ u v : ℂ) (z : ℝ) :
    density (action m ℓ) z ![q,σ] ![u,v] =
    ((u + ℓ / z * σ)^2 + v^2 - q^2 - (1 + m / z^2) * σ^2) / (2 * (z:ℂ)^2) := by
  simp [density, form, action, Fin.sum_univ_two, div_eq_mul_inv]
  ring

/-!
## B. Momentum equations
-/

/-- Two-field trajectory and shifted velocity in the adiabatic slot. -/
def coordinates (q σ : Wave) : QFT.Quadratic.Path (Fin 2) := fun z => ![q z, σ z]

/-- Velocity vector with the shift undone. -/
def velocities (ℓ : ℂ) (σ p v : Wave) : QFT.Quadratic.Path (Fin 2) :=
  fun z => ![p z - ℓ / z * σ z, v z]

lemma momentum_eq (m ℓ : ℂ) (q σ p v : Wave) (z : ℝ) :
    momentum (action m ℓ) z (coordinates q σ z) (velocities ℓ σ p v z) =
    ![p z / (z:ℂ)^2, v z / (z:ℂ)^2] := by
  funext i
  fin_cases i <;> simp [momentum, coordinates, velocities, action, Fin.sum_univ_two] <;> ring

lemma scaled (p : Wave) (f : ℂ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ => p t / (t:ℂ)^2) (f / (z:ℂ)^2) z ↔
      HasDerivAt p (2 / (z:ℂ) * p z + f) z := by
  have hn := ofReal_ne_zero.mpr hz.ne'
  have hd := (hasDerivAt_id' z).ofReal_comp.pow 2
  constructor
  · intro h
    apply ((h.mul hd).congr_of_eventuallyEq ?_).congr_deriv
    · simp only [Pi.pow_apply, ofReal_one, Nat.cast_ofNat]
      field_simp
      ring
    · filter_upwards [Ioi_mem_nhds hz] with t ht
      exact (div_mul_cancel₀ _ (pow_ne_zero 2 (ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'))).symm
  · intro h
    apply (h.div hd (pow_ne_zero 2 hn)).congr_deriv
    simp only [Pi.pow_apply, ofReal_one, Nat.cast_ofNat]
    field_simp
    ring

lemma solves_iff (m ℓ : ℂ) (q σ : Wave) :
    Solves m ℓ q σ ↔ ∃ p v : Wave, ∀ z : ℝ, 0 < z →
      Euler (action m ℓ) (coordinates q σ) (velocities ℓ σ p v) z := by
  unfold Solves
  refine exists_congr fun p => exists_congr fun v => forall_congr' fun z =>
    forall_congr' fun hz => ?_
  have hf : force (action m ℓ) z (coordinates q σ z) (velocities ℓ σ p v z) =
      ![-q z / (z:ℂ)^2, (-(1 + m / z^2) * σ z + ℓ / z * p z) / (z:ℂ)^2] := by
    funext i
    fin_cases i <;> simp [force, action, coordinates, velocities] <;> ring
  simp only [euler_iff, momentum_eq, hf, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [scaled p _ hz, scaled v _ hz]
  simp [coordinates, velocities, sub_eq_add_neg, add_assoc, and_assoc, ← neg_mul]

/-!
## C. Mixed external legs
-/

lemma external_of_action {ι : Type} [Fintype ι] {m ℓ : ℂ} {q σ : ι → Wave}
    (h : ∀ b, ∃ p v : Wave, ∀ z : ℝ, 0 < z →
      Euler (action m ℓ) (coordinates (q b) (σ b)) (velocities ℓ (σ b) p v) z)
    (Q : ι → ℂ) : Solves m ℓ (external q Q) (external σ Q) :=
  solves_external (fun b => (solves_iff m ℓ _ _).mpr (h b)) Q

end Cosmology.Inflation.TwoField
