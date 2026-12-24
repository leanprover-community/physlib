/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Graph

/-!
# Wick contractions within interaction vertices

Select connected contractions at a fixed loop order with optional self-contractions.

## i. Overview

A pair of different slots at one interaction vertex can form a loop when the
monomial is not normal ordered. External fields must still attach to vertices.
The two orientations of every line must pass the field compatibility test.

## ii. Key results

- `PairingRule.select_normal` recovers the normal-ordered contraction list.
- `PairingRule.length_graph` proves that graph construction retains every line.

## iii. Table of contents

- A. Interaction rules
- B. Counting lines

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {α : Type} {n : ℕ}

/-!
## A. Interaction rules
-/

/-- Field compatibility and the normal-ordering convention for interaction vertices. -/
structure PairingRule (α : Type) where
  /-- Permitted field labels in one orientation of a line. -/
  contracts : α → α → Bool
  /-- Whether two slots at the same interaction vertex may contract. -/
  allowSelf : Bool

namespace PairingRule

/-- Test one orientation of a line. External fields never contract with one another. -/
def allowed (r : PairingRule α) (w : Word α n) (i j : Fin w.length) : Bool :=
  (decide ((w.get i).site ≠ (w.get j).site) || (r.allowSelf && (w.get i).site.isSome)) &&
    r.contracts (w.get i).field (w.get j).field

/-- Connected contractions at loop order `ℓ`, counting each self-contraction as one line. -/
def select (r : PairingRule α) (ℓ : ℕ) (w : Word α n) : List (Partners w) :=
  (pairings (r.allowed w)).filter (atLoopOrder ℓ w)

variable {r : PairingRule α} {ℓ : ℕ} {w : Word α n} {p : Partners w}

/-- The connected terms are exactly the eligible full pairings at the given loop order. -/
lemma mem_select :
    p ∈ r.select ℓ w ↔ (Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
      ∀ i, r.allowed w i (p i) = true) ∧
      (0 < n ∧ (internal w p).length + 1 = n + ℓ) ∧ connected (internal w p) = true := by
  simp only [select, atLoopOrder, List.mem_filter, mem_pairings, Bool.and_eq_true,
    decide_eq_true_eq]

lemma select_nodup (r : PairingRule α) (ℓ : ℕ) (w : Word α n) : (r.select ℓ w).Nodup :=
  (pairings_nodup _).filter _

/-- Normal ordering recovers the original enumeration, including its order. -/
lemma select_normal (ok : α → α → Bool) (ℓ : ℕ) (w : Word α n) :
    (PairingRule.mk ok false).select ℓ w = contractions ok ℓ w := by
  have h : (PairingRule.mk ok false).allowed w = compatible ok w := by
    funext i j
    simp [allowed, compatible]
  rw [select, contractions, h]

end PairingRule

/-!
## B. Counting lines
-/

variable {w : Word α n} {p : Partners w}

/-- Every selected line has an interaction endpoint, so the graph retains all lines. -/
lemma PairingRule.length_graph {r : PairingRule α} {ℓ : ℕ} (h : p ∈ r.select ℓ w) :
    (graph w p).length = (lines w p).length := by
  rw [graph, List.filterMap_length_eq_length]
  intro i _
  have ha := (mem_select.mp h).1.2.2 i
  cases hx : (w.get i).site <;> cases hy : (w.get (p i)).site <;>
    simp [-List.get_eq_getElem, allowed, hx, hy] at ha ⊢

end QFT.Wick
