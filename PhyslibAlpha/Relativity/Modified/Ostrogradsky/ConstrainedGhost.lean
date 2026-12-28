/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Ostrogradsky.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Constrained Ostrogradsky ghost and the zero-Hamiltonian constraint

Positive matter energy can be exactly cancelled by a constrained negative-energy ghost mode.

## i. Overview

Ostrogradsky's theorem shows that the Hamiltonian of a free higher-derivative system is
unbounded below. In a gravitational system, however, background independence imposes the
Hamiltonian constraint that the total Hamiltonian vanishes identically (Hamada 2026). Under
this constraint the ghost is not a free negative-energy mode: its momentum is fixed by the
matter energy, and its negative energy cancels the positive energy of matter.

For the higher-derivative oscillator with matter energy `ρ > 0`, the total canonical
Hamiltonian is `H_total = H_ost + ρ`. If the oscillator velocity is nonzero, there is a unique
oscillator momentum `p₁` that makes `H_total = 0`, and the oscillator energy is then `-ρ < 0`.
Conversely, when the velocity vanishes the oscillator energy is non-negative, so it cannot
cancel positive matter energy. Thus the zero-total-Hamiltonian constraint requires a nonzero
ghost velocity and confines the ghost to the constrained value of `p₁`.

## ii. Key results

- `HigherDerivativeOscillator.totalHamiltonian` : total canonical Hamiltonian `H_ost + ρ`.
- `HigherDerivativeOscillator.hamiltonian_nonneg_of_velocity_eq_zero`,
  `HigherDerivativeOscillator.totalHamiltonian_pos_of_velocity_eq_zero` : a state with zero
  ghost velocity has non-negative oscillator energy and strictly positive total energy for
  positive matter energy.
- `HigherDerivativeOscillator.exists_totalHamiltonian_eq_zero`,
  `HigherDerivativeOscillator.totalHamiltonian_eq_zero_iff`,
  `HigherDerivativeOscillator.velocity_ne_zero_of_constraint` : zero total Hamiltonian fixes
  the ghost momentum uniquely and forces a nonzero ghost velocity.
- `HigherDerivativeOscillator.oscillatorEnergy_eq_neg_matter`,
  `HigherDerivativeOscillator.oscillatorEnergy_neg_of_constraint` : the constrained ghost has
  negative energy that cancels the positive matter energy.

## iii. Table of contents

- A. Zero-Hamiltonian constraint and constrained ghost energy

## iv. References

* Ken-ji Hamada, *Ostrogradsky's Theorem is Incompatible with Background Independence in
  Quantum Gravity*, arXiv:2608.17364 (2026), Sec. 2-3
  (https://arxiv.org/abs/2608.17364). [ref: Hamada2026]
* Mikhail Ostrogradsky, *Mémoires sur les équations différentielles, relatives au problème des
  isopérimètres*, *Mémoires de l'Académie Impériale des Sciences de Saint-Pétersbourg* 6, pp.
  385-517 (1850). [ref: Ostrogradsky1850]
* Richard P. Woodard, *The Theorem of Ostrogradsky*, *Scholarpedia* (2015), Sec. 2
  (https://arxiv.org/pdf/1506.02210#page=3). [ref: Woodard2015]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace Ostrogradsky

/-!

## A. Zero-Hamiltonian constraint and constrained ghost energy

The canonical Ostrogradsky Hamiltonian is evaluated with the acceleration equal to the
canonical momentum `p₂`. Adding a positive matter energy `ρ` gives the total Hamiltonian whose
vanishing is the gravitational Hamiltonian constraint.

-/

/-- Total canonical Hamiltonian `H_ost + ρ` of a higher-derivative oscillator together with
matter energy `ρ`, with the acceleration set to the canonical momentum `p₂`. -/
noncomputable def HigherDerivativeOscillator.totalHamiltonian
    (H : HigherDerivativeOscillator) (q v p₁ p₂ ρ : ℝ) : ℝ :=
  H.hamiltonian v p₂ p₁ p₂ q + ρ

/-- Explicit canonical form of the total Hamiltonian:
`H_total = p₁ v + p₂² / 2 + m² q² / 2 + ρ`. -/
lemma HigherDerivativeOscillator.totalHamiltonian_expand (H : HigherDerivativeOscillator)
    (q v p₁ p₂ ρ : ℝ) :
    H.totalHamiltonian q v p₁ p₂ ρ =
      p₁ * v + p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2 + ρ := by
  simp only [HigherDerivativeOscillator.totalHamiltonian,
    HigherDerivativeOscillator.hamiltonian]
  ring

/-- With zero ghost velocity, the higher-derivative oscillator energy is non-negative. -/
lemma HigherDerivativeOscillator.hamiltonian_nonneg_of_velocity_eq_zero
    (H : HigherDerivativeOscillator) (q p₁ p₂ : ℝ) :
    0 ≤ H.hamiltonian 0 p₂ p₁ p₂ q := by
  simp only [HigherDerivativeOscillator.hamiltonian, mul_zero, zero_add]
  have hsq : p₂ * p₂ - p₂ ^ 2 / 2 = p₂ ^ 2 / 2 := by ring
  rw [hsq]
  have hp : 0 ≤ p₂ ^ 2 / 2 := by positivity
  have hm : 0 ≤ H.m ^ 2 * q ^ 2 := mul_nonneg (sq_nonneg H.m) (sq_nonneg q)
  linarith

/-- With zero ghost velocity and positive matter energy, the total Hamiltonian is positive, so
it cannot vanish. -/
lemma HigherDerivativeOscillator.totalHamiltonian_pos_of_velocity_eq_zero
    (H : HigherDerivativeOscillator) (q p₁ p₂ ρ : ℝ) (hρ : 0 < ρ) :
    0 < H.totalHamiltonian q 0 p₁ p₂ ρ := by
  have hnonneg : 0 ≤ H.hamiltonian 0 p₂ p₁ p₂ q :=
    H.hamiltonian_nonneg_of_velocity_eq_zero q p₁ p₂
  simp only [HigherDerivativeOscillator.totalHamiltonian]
  linarith

/-- For any nonzero ghost velocity and positive matter energy, there is an oscillator momentum
`p₁` that makes the total Hamiltonian vanish. -/
lemma HigherDerivativeOscillator.exists_totalHamiltonian_eq_zero
    (H : HigherDerivativeOscillator) (q v p₂ ρ : ℝ) (hv : v ≠ 0) :
    ∃ p₁ : ℝ, H.totalHamiltonian q v p₁ p₂ ρ = 0 := by
  refine ⟨-(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) / v, ?_⟩
  rw [HigherDerivativeOscillator.totalHamiltonian_expand]
  have hcancel : (-(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) / v) * v =
      -(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) := by
    rw [div_mul_cancel₀ _ hv]
  rw [hcancel]
  ring

/-- For nonzero ghost velocity, the zero-total-Hamiltonian constraint fixes the oscillator
momentum `p₁` uniquely. -/
lemma HigherDerivativeOscillator.totalHamiltonian_eq_zero_iff
    (H : HigherDerivativeOscillator) (q v p₁ p₂ ρ : ℝ) (hv : v ≠ 0) :
    H.totalHamiltonian q v p₁ p₂ ρ = 0 ↔
      p₁ = -(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) / v := by
  rw [HigherDerivativeOscillator.totalHamiltonian_expand]
  constructor
  · intro h
    have hlin : p₁ * v = -(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) := by
      linarith
    rw [eq_div_iff hv]
    linarith
  · intro h
    rw [h]
    have hcancel : (-(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) / v) * v =
        -(ρ + (p₂ ^ 2 / 2 + H.m ^ 2 * q ^ 2 / 2)) := by
      rw [div_mul_cancel₀ _ hv]
    rw [hcancel]
    ring

/-- Under the zero-total-Hamiltonian constraint with positive matter energy, the ghost velocity
must be nonzero. -/
lemma HigherDerivativeOscillator.velocity_ne_zero_of_constraint
    (H : HigherDerivativeOscillator) (q v p₁ p₂ ρ : ℝ) (hρ : 0 < ρ)
    (hconstraint : H.totalHamiltonian q v p₁ p₂ ρ = 0) : v ≠ 0 := by
  intro hv
  subst v
  have hpos := H.totalHamiltonian_pos_of_velocity_eq_zero q p₁ p₂ ρ hρ
  linarith

/-- Under the zero-total-Hamiltonian constraint, the higher-derivative oscillator energy is
exactly minus the matter energy. -/
lemma HigherDerivativeOscillator.oscillatorEnergy_eq_neg_matter
    (H : HigherDerivativeOscillator) (q v p₁ p₂ ρ : ℝ)
    (hconstraint : H.totalHamiltonian q v p₁ p₂ ρ = 0) :
    H.hamiltonian v p₂ p₁ p₂ q = -ρ := by
  simp only [HigherDerivativeOscillator.totalHamiltonian] at hconstraint
  linarith

/-- Under the zero-total-Hamiltonian constraint with positive matter energy, the constrained
ghost energy is negative. -/
lemma HigherDerivativeOscillator.oscillatorEnergy_neg_of_constraint
    (H : HigherDerivativeOscillator) (q v p₁ p₂ ρ : ℝ) (hρ : 0 < ρ)
    (hconstraint : H.totalHamiltonian q v p₁ p₂ ρ = 0) :
    H.hamiltonian v p₂ p₁ p₂ q < 0 := by
  rw [H.oscillatorEnergy_eq_neg_matter q v p₁ p₂ ρ hconstraint]
  linarith

end Ostrogradsky

end GeneralRelativity.Modified
