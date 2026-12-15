/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Evaluation
public import PhyslibAlpha.QFT.Wick.Statistics

/-!
# Contour expansion of Physlib field operators

Use the field statistics for both the Wick permutation and the ordering of each line.

## i. Overview

Read the parity and the sign of each pairing from the same field specification.
The user supplies additional selection rules, such as charge conservation,
and raw two-point functions for the chosen state.

## ii. Key results

- `fieldExpansion_statistics` excludes lines between opposite statistics.
- `fieldExpansion_contour` uses the native exchange sign for each reversed pair.

## iii. Table of contents

- A. Allowed pairings
- B. Ordering a pair

## iv. References

- Physlib, `FieldSpecification.fieldOpStatistic`, `WickContraction.sign`
  and `FieldStatistic.exchangeSign`.
-/

open QFT.Wick
@[expose] public noncomputable section
namespace QFT.InIn

variable {𝓕 : FieldSpecification}

/-!
## A. Allowed pairings
-/

/-- The permutation sign acts on the full word, before line labels forget slot numbers. -/
def fieldExpansion (r : PairingRule 𝓕.FieldOp) : Expansion 𝓕.FieldOp where
  odd f := decide (𝓕.fieldOpStatistic f = .fermionic)
  rule := ⟨fun f g => decide (𝓕.fieldOpStatistic f = 𝓕.fieldOpStatistic g) && r.contracts f g,
    r.allowSelf⟩
  weight w _ hp := pairingSign w hp

/-- Even a rule allowing arbitrary species pairs cannot mix bosons and fermions. -/
lemma fieldExpansion_statistics {n ℓ : ℕ} {w : Word 𝓕.FieldOp n} {p : Partners w}
    {r : PairingRule 𝓕.FieldOp} (h : p ∈ (fieldExpansion r).rule.select ℓ w) (i : Fin w.length) :
    𝓕.fieldOpStatistic (w.get i).field = 𝓕.fieldOpStatistic (w.get (p i)).field := by
  have hi := (PairingRule.mem_select.mp h).1.2.2 i
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).2).1

/-!
## B. Ordering a pair
-/

/-- Only a pair of fermionic operators changes sign on exchange. -/
lemma gradedPropagator_eq_propagator_exchangeSign (a b : FieldStatistic) (later l r : Bool)
    (P : Pair) :
    gradedPropagator (decide (a = .fermionic ∧ b = .fermionic)) later l r P =
      propagator later l r P.greater (FieldStatistic.exchangeSign a b * P.lesser) := by
  cases a <;> cases b <;> simp [gradedPropagator, FieldStatistic.exchangeSign]

/-- The exchange on a single propagator uses the statistics of its two endpoints. -/
lemma fieldExpansion_contour (r : PairingRule 𝓕.FieldOp) (f g : 𝓕.FieldOp)
    (o : TimeOrder) (a b : Branch) (P : Pair) :
    contourPropagator ((fieldExpansion r).odd f && (fieldExpansion r).odd g) o a b P =
      propagator o.firstLater a.isForward b.isForward P.greater
        (FieldStatistic.exchangeSign (𝓕.fieldOpStatistic f) (𝓕.fieldOpStatistic g) * P.lesser) := by
  rw [← gradedPropagator_eq_propagator_exchangeSign, contourPropagator]
  simp [fieldExpansion]

end QFT.InIn
