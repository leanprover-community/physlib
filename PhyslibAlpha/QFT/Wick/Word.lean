/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Finiteness.Attr

/-!
# Ordered fields of a Wick expansion

Record the field and interaction site of each slot in the ordered product.

## i. Overview

External observables precede the fields of the interaction vertices.
Positions distinguish identical fields and retain their original operator order.

## ii. Key results

- `word` keeps field labels and insertion sites.
- `compatible` tests the normal-ordered selection rule.

## iii. Table of contents

- A. Ordered field positions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

/-!
## A. Ordered field positions
-/

variable {α : Type} {n : ℕ}

/-- A field position at a vertex. The value none indicates an external insertion. -/
structure Slot (α : Type) (n : ℕ) where
  /-- Insertion vertex, or none for an external position. -/
  site : Option (Fin n)
  /-- Field and derivative data at this position. -/
  field : α
  deriving DecidableEq, Repr

/-- Slots indexed by their place in the Wick word. -/
abbrev Word (α : Type) (n : ℕ) := List (Slot α n)

/-- The Wick word for external legs and an ordered choice of monomials. -/
def word (ext : List α) (V : Fin n → List α) : Word α n :=
  ext.map (Slot.mk none) ++ (List.finRange n).flatMap fun v =>
    (V v).map (Slot.mk (some v))

/-- A partner position for every slot. Pairing rules certify validity. -/
abbrev Partners (w : Word α n) := Fin w.length → Fin w.length

/-- Test labels only for distinct sites. External insertions share one site. -/
def compatible (ok : α → α → Bool) (w : Word α n) (i j : Fin w.length) : Bool :=
  decide ((w.get i).site ≠ (w.get j).site) && ok (w.get i).field (w.get j).field

end QFT.Wick
