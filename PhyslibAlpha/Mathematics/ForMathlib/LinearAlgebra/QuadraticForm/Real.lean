/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Sylvester's law of inertia: the classification

Two nondegenerate real quadratic forms of the same finite dimension and the same negative index
are equivalent (`QuadraticForm.equivalent_of_finrank_eq_of_sigNeg_eq`).

## i. Overview

This is the classification
half of Sylvester's law of inertia, beside the existence half
(`QuadraticForm.equivalent_one_neg_one_weighted_sum_squared`) and the uniqueness of the counts
(`QuadraticForm.sigNeg_of_equiv_weightedSumSquares`): both forms are sums of squares with weights
`±1` and the same number of negative weights, which agree after reindexing
(`QuadraticForm.isometryEquivWeightedSumSquaresComp`).

* `QuadraticForm.isometryEquivWeightedSumSquaresComp`: the isometry
  `∑ w(σ i) xᵢ² ≅ ∑ w_k y_k²` reindexing a weighted sum of squares along `σ`.

## ii. Key results

* `QuadraticForm.equivalent_of_finrank_eq_of_sigNeg_eq`: Sylvester's classification of
  nondegenerate real quadratic forms by dimension and negative index.

## iii. Table of contents

- A. Sylvester's law of inertia

## iv. References

* `Mathlib.LinearAlgebra.QuadraticForm.Real`
* `Mathlib.LinearAlgebra.QuadraticForm.Signature`
-/

/-!
## A. Sylvester's law of inertia
-/

open Module QuadraticMap

namespace QuadraticForm

public section

/-- Reindexing a weighted sum of squares along `σ : ι ≃ κ`: `∑ w(σ i) xᵢ²` is isometric to
`∑ w_k y_k²` by `x ↦ x ∘ σ⁻¹`. -/
noncomputable def isometryEquivWeightedSumSquaresComp {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (w : κ → R) (σ : ι ≃ κ) :
    IsometryEquiv (weightedSumSquares R (w ∘ σ)) (weightedSumSquares R w) where
  __ := LinearEquiv.funCongrLeft R R σ.symm
  map_app' x := by
    simp only [weightedSumSquares_apply, Function.comp_apply, smul_eq_mul]
    rw [← Equiv.sum_comp σ]
    simp

/-- **Sylvester's law of inertia, classification**: two nondegenerate real quadratic forms of the
same finite dimension and the same negative index `sigNeg` are equivalent. -/
lemma equivalent_of_finrank_eq_of_sigNeg_eq {M M' : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M']
    {Q : QuadraticForm ℝ M} {Q' : QuadraticForm ℝ M'}
    (hQ : (associated (R := ℝ) Q).SeparatingLeft) (hQ' : (associated (R := ℝ) Q').SeparatingLeft)
    (hdim : finrank ℝ M = finrank ℝ M') (hneg : sigNeg Q = sigNeg Q') : Equivalent Q Q' := by
  classical
  obtain ⟨w, hw, hQw⟩ := Q.equivalent_one_neg_one_weighted_sum_squared hQ
  obtain ⟨w', hw', hQw'⟩ := Q'.equivalent_one_neg_one_weighted_sum_squared hQ'
  -- the numbers of negative weights agree
  have hncard (n : ℕ) (u : Fin n → ℝ) :
      Fintype.card {i // u i < 0} = {i | u i < 0}.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  have hneg' : Fintype.card {i // w i < 0} = Fintype.card {j // w' j < 0} := by
    rw [hncard, hncard, ← sigNeg_of_equiv_weightedSumSquares hQw,
      ← sigNeg_of_equiv_weightedSumSquares hQw', hneg]
  -- a bijection of the indices matching the weights
  have hcard (b : Bool) : Fintype.card {i // decide (w i < 0) = b} =
      Fintype.card {j // decide (w' j < 0) = b} := by
    cases b
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp : {i // decide (w i < 0) =
          false} ≃ {i // ¬ w i < 0}), Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp :
          {j // decide (w' j < 0) = false} ≃ {j // ¬ w' j < 0}), Fintype.card_subtype_compl,
        Fintype.card_subtype_compl, hneg', Fintype.card_fin, Fintype.card_fin, hdim]
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp : {i // decide (w i < 0) =
          true} ≃ {i // w i < 0}), Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp :
          {j // decide (w' j < 0) = true} ≃ {j // w' j < 0}), hneg']
  set σ : Fin (finrank ℝ M) ≃ Fin (finrank ℝ M') :=
    Equiv.ofFiberEquiv fun b ↦ Fintype.equivOfCardEq (hcard b)
  have hσ (i : Fin (finrank ℝ M)) : w' (σ i) = w i := by
    have h : decide (w' (σ i) < 0) = decide (w i < 0) :=
      Equiv.ofFiberEquiv_map (fun b ↦ Fintype.equivOfCardEq (hcard b)) i
    rcases hw i with h1 | h1 <;> rcases hw' (σ i) with h2 | h2 <;> simp only [h1, h2] at h ⊢ <;>
      norm_num at h
  have hww : w = w' ∘ σ := funext fun i ↦ (hσ i).symm
  rw [hww] at hQw
  exact hQw.trans (⟨isometryEquivWeightedSumSquaresComp w' σ⟩ : Equivalent _ _) |>.trans
    hQw'.symm

end

end QuadraticForm
