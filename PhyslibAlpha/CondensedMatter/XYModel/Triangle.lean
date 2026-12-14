/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import PhyslibAlpha.CondensedMatter.XYModel.Basic

/-!

# Frustration on an XY triangle

Three antiferromagnetically coupled planar spins minimize their energy at 120 degrees.

## i. Overview

Three spins cannot be antiparallel in pairs. Instead, they can make their vector sum
vanish. The complete-graph energy then gives a sharp lower bound. The three pairwise
cosines are all `-1/2`, which fixes the spin directions up to a common rotation and reflection.

## ii. Key results

- `isGroundState_triangle_iff` characterizes ground states by vanishing magnetization.
- `cos_sub_of_isGroundState_triangle` gives the relative angle on every bond.

## iii. Table of contents

- A. A minimizing configuration
- B. Relative directions in every ground state

## iv. References

* S. Bekhechi, B. W. Southern, A. Peles and D. Mouhanna, Short-time dynamics of a family of
  XY noncollinear magnets, p. 1, Eq. (1). [ref: bekhechi_xy]
  https://arxiv.org/pdf/cond-mat/0511640#page=1

-/

@[expose] public section

namespace CondensedMatter.XYModel

open Real Finset

/-! ## A. A minimizing configuration -/

/-- Three spins with the same exchange coupling on all three bonds. -/
def triangle (J : ℝ) : XYModel (⊤ : SimpleGraph (Fin 3)) := ⟨J⟩

/-- Three equally spaced spins, in counterclockwise order starting on the positive x-axis. -/
noncomputable def triad : Fin 3 → ℝ := ![0, 2 * π / 3, -(2 * π / 3)]

lemma magnetizationSq_triad : magnetizationSq univ triad = 0 := by
  rw [magnetizationSq_eq_zero_iff]
  have hc : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  norm_num [triad, Fin.sum_univ_three, hc]

/-- The 120-degree configuration has energy `3 J / 2` for uniform exchange coupling `J`. -/
lemma energy_triad (J : ℝ) : (triangle J).energy univ triad = 3 * J / 2 := by
  rw [energy_complete, magnetizationSq_triad]
  simp [triangle]
  ring

/-- The antiferromagnetic triangle attains its energy lower bound at the triad. -/
lemma isGroundState_triad {J : ℝ} (hJ : J ≤ 0) : (triangle J).IsGroundState univ triad := by
  intro θ
  rw [energy_complete, energy_complete, magnetizationSq_triad]
  apply mul_le_mul_of_nonneg_left
  · exact sub_le_sub (add_nonneg (sq_nonneg _) (sq_nonneg _)) le_rfl
  · exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hJ (by norm_num))

/-! ## B. Relative directions in every ground state -/

/-- For strictly antiferromagnetic exchange the ground states are exactly the configurations
with vanishing total spin. -/
lemma isGroundState_triangle_iff {J : ℝ} (hJ : J < 0) (θ : Fin 3 → ℝ) :
    (triangle J).IsGroundState univ θ ↔ magnetizationSq univ θ = 0 := by
  have hmin := isGroundState_triad hJ.le
  constructor
  · intro h
    have he := le_antisymm (h triad) (hmin θ)
    rw [energy_complete, energy_complete, magnetizationSq_triad] at he
    exact sub_left_inj.mp (mul_left_cancel₀ (by simp [triangle, hJ.ne]) he)
  · intro hz φ
    rw [energy_complete, hz, ← magnetizationSq_triad, ← energy_complete]
    exact hmin φ

/-- Each pair of distinct spins in a ground state makes an angle of 120 degrees. -/
lemma cos_sub_of_isGroundState_triangle {J : ℝ} (hJ : J < 0) {θ : Fin 3 → ℝ}
    (hθ : (triangle J).IsGroundState univ θ) {i j : Fin 3} (hij : i ≠ j) :
    cos (θ i - θ j) = -(1 / 2) := by
  obtain ⟨hc, hs⟩ := (magnetizationSq_eq_zero_iff univ θ).mp
    ((isGroundState_triangle_iff hJ θ).mp hθ)
  have third : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3,
      x ≠ z ∧ y ≠ z ∧ (univ : Finset (Fin 3)) = {x, y, z} := by decide
  obtain ⟨k, hik, hjk, hu⟩ := third i j hij
  simp [hu, hij, hik, hjk] at hc hs
  have hk := sin_sq_add_cos_sq (θ k)
  rw [show sin (θ k) = -(sin (θ i) + sin (θ j)) by linarith,
    show cos (θ k) = -(cos (θ i) + cos (θ j)) by linarith] at hk
  rw [cos_sub]
  nlinarith only [hk, sin_sq_add_cos_sq (θ i), sin_sq_add_cos_sq (θ j)]

end CondensedMatter.XYModel
