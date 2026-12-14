/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.Sign.Basic
public import PhyslibAlpha.QFT.Wick.Graph
public import PhyslibAlpha.QFT.Wick.LineProduct

/-!
# Wick signs of labelled graphs

Compute the permutation sign before replacing paired slots by graph edges.

## i. Overview

The field specification assigns a statistic to each operator. The sign for
bringing partners together depends on their positions in the original word.

## ii. Key results

- `pairingSign` uses the same contraction as the line product.
- `map_snd_signedGraphs_eq_loopGraphs` recovers the labelled graphs in order.

## iii. Table of contents

- A. Signs of partner maps

## iv. References

- Physlib, `WickContraction.sign`.
-/

@[expose] public noncomputable section
namespace QFT.Wick

/-!
## A. Signs of partner maps
-/

variable {𝓕 : FieldSpecification} {n : ℕ}

/-- The Wick permutation sign in the original slot order, before drawing the graph. -/
def pairingSign (w : Word 𝓕.FieldOp n) {ok : Fin w.length → Fin w.length → Bool}
    {p : Partners w} (hp : p ∈ pairings ok) : ℂ :=
  WickContraction.sign (w.map Slot.field) (fieldContraction w hp)

/-- Forget connectivity and loop order while retaining the field and site restrictions. -/
lemma mem_pairings_of_mem_contractions {α : Type} {ok : α → α → Bool} {ℓ : ℕ}
    {w : Word α n} {p : Partners w} (hp : p ∈ contractions ok ℓ w) :
    p ∈ pairings (compatible ok w) :=
  mem_pairings.mpr (mem_contractions.mp hp).1

/-- Pair the sign in the original operator order with the graph of each connected contraction. -/
def signedGraphs (ok : 𝓕.FieldOp → 𝓕.FieldOp → Bool) (ℓ : ℕ) (w : Word 𝓕.FieldOp n) :=
  (contractions ok ℓ w).attach.map fun p =>
    (pairingSign w (mem_pairings_of_mem_contractions p.property), graph w p.val)

lemma map_snd_signedGraphs_eq_loopGraphs (ok : 𝓕.FieldOp → 𝓕.FieldOp → Bool) (ℓ : ℕ)
    (w : Word 𝓕.FieldOp n) :
    (signedGraphs ok ℓ w).map Prod.snd = loopGraphs ok ℓ w := by
  simp [signedGraphs, loopGraphs, Function.comp_def]

end QFT.Wick
