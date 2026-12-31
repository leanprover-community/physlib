/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Mueller

/-!

# Finite incoherent mixtures of Jones systems

A diagonal witness detects some Mueller actions with no incoherent Jones realization.

## i. Overview

A finite sum of deterministic Jones responses with nonnegative weights models
incoherent superposition. The weights need not sum to one and the device may have gain.
One linear combination of the four diagonal entries is necessarily nonnegative.
This gives an obstruction to realizability using only four real numbers.

## ii. Key results

- `Optics.MuellerMatrix.IsMixture` specifies the permitted Jones realizations.
- `Optics.MuellerMatrix.mixtureWitness_nonneg` gives a necessary condition.

## iii. Table of contents

- A. A linear witness
- B. Nonnegative Jones mixtures

## iv. References

The coordinate and sign conventions follow `Physlib.Optics.Polarization.Mueller`.

-/

@[expose] public section

open scoped NNReal Matrix

noncomputable section

namespace Optics
namespace MuellerMatrix

/-!

## A. A linear witness

-/

/-- The linear combination of diagonal entries tested by the antisymmetric mode. -/
def rawMixtureWitness (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 - A 1 1 - A 2 2 + A 3 3

/-- Evaluate the diagonal witness on the matrix of a Mueller action. -/
def mixtureWitness (M : MuellerMatrix) : ℝ := rawMixtureWitness M.mat

/-- On a single Jones system the witness is a squared modulus. -/
lemma mixtureWitness_jones (J : JonesMatrix) :
    mixtureWitness J.toMueller = Complex.normSq (J.mat 0 1 - J.mat 1 0) := by
  simp [mixtureWitness, rawMixtureWitness, JonesMatrix.toMueller, JonesMatrix.toMuellerMat,
    LinearMap.toMatrix'_apply, JonesMatrix.stokesLinearMap, JonesMatrix.rawToCoherency,
    JonesMatrix.rawToStokes, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply]
  ring

lemma mixtureWitness_add (M N : MuellerMatrix) :
    mixtureWitness (M + N) = mixtureWitness M + mixtureWitness N := by
  simp [mixtureWitness, rawMixtureWitness]
  ring

lemma mixtureWitness_smul (a : ℝ≥0) (M : MuellerMatrix) :
    mixtureWitness (a • M) = (a : ℝ) * mixtureWitness M := by
  simp [mixtureWitness, rawMixtureWitness]
  ring

/-!

## B. Nonnegative Jones mixtures

-/

/-- A finite nonnegative sum of Jones-induced Mueller matrices, with arbitrary total weight. -/
def IsMixture (M : MuellerMatrix) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ≥0) (J : Fin n → JonesMatrix), M = ∑ i, a i • (J i).toMueller

/-- A negative value rules out every finite incoherent Jones mixture. -/
lemma mixtureWitness_nonneg {M : MuellerMatrix} (h : IsMixture M) : 0 ≤ mixtureWitness M := by
  obtain ⟨n, a, J, rfl⟩ := h
  suffices ∀ S : Finset (Fin n), 0 ≤ mixtureWitness (∑ i ∈ S, a i • (J i).toMueller) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [mixtureWitness, rawMixtureWitness]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, mixtureWitness_add, mixtureWitness_smul, mixtureWitness_jones]
    exact add_nonneg (mul_nonneg (a i).coe_nonneg (Complex.normSq_nonneg _)) ih

end MuellerMatrix
end Optics

end
