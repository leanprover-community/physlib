/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Contractions

/-!
# Labelled Wick graphs

Turn a pairing into a list of lines and retain the multiplicity of each graph.

## i. Overview

Forgetting the original slot numbers can produce repeated edge lists.
They contribute the multiplicity of a diagram. Evaluate permutation signs
before dropping the slot numbers.

## ii. Key results

- `graph` records both endpoint labels on every interaction line.
- `weighted_eq_map_loopGraphs` recovers the graph list for weights independent of slot numbers.

## iii. Table of contents

- A. Labelled graphs

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {α : Type} {n : ℕ}

/-!
## A. Labelled graphs
-/

/-- Every line ends at a local vertex and starts either at an external
insertion or another local vertex. -/
structure Edge (α : Type) (n : ℕ) where
  /-- External index or first local vertex. -/
  source : Sum ℕ (Fin n)
  /-- Vertex at the other endpoint. -/
  target : Fin n
  /-- Field at the first endpoint. -/
  left : α
  /-- Field at the second endpoint. -/
  right : α
  deriving DecidableEq, Repr

/-- An external leg from insertion i to vertex v. -/
@[match_pattern] def Edge.boundary (i : ℕ) (v : Fin n) (f g : α) : Edge α n :=
  ⟨.inl i, v, f, g⟩

/-- An internal line between two local vertices. -/
@[match_pattern] def Edge.bulk (v w : Fin n) (f g : α) : Edge α n :=
  ⟨.inr v, w, f, g⟩

/-- A list of lines. Repeated lists retain the multiplicity of Wick labellings. -/
abbrev Graph (α : Type) (n : ℕ) := List (Edge α n)

/-- Forget vertex port numbers, retaining both field labels. Lines joining two external
slots are omitted. The pairing selection rule excludes them in a connected expansion. -/
def graph (w : Word α n) (p : Partners w) : Graph α n :=
  (lines w p).filterMap fun i =>
    let x := w.get i
    let y := w.get (p i)
    match x.site, y.site with
    | none, some v => some (.boundary i.val v x.field y.field)
    | some v, some u => some (.bulk v u x.field y.field)
    | some v, none => some (.boundary (p i).val v y.field x.field)
    | none, none => none

/-- The connected graph list including the multiplicity of each labelling. -/
def loopGraphs (ok : α → α → Bool) (ℓ : ℕ) (w : Word α n) :=
  (contractions ok ℓ w).map (graph w)

/-- All connected tree terms of a given Wick word. -/
def graphs (ok : α → α → Bool) (w : Word α n) := loopGraphs ok 0 w

lemma length_graphs (ok : α → α → Bool) (w : Word α n) :
    (graphs ok w).length = (trees ok w).length :=
  List.length_map _

/-- Keep the original partner map until the diagram weight, e.g. a Wick sign,
has been evaluated. The label-only graph can forget the order of identical slots. -/
def weighted {β : Type} (ok : α → α → Bool) (ℓ : ℕ) (w : Word α n)
    (f : Partners w → Graph α n → β) :=
  (contractions ok ℓ w).map fun p => f p (graph w p)

lemma weighted_eq_map_loopGraphs {β : Type} (ok : α → α → Bool) (ℓ : ℕ) (w : Word α n)
    (f : Graph α n → β) :
    weighted ok ℓ w (fun _ => f) = (loopGraphs ok ℓ w).map f := by
  simp [weighted, loopGraphs]

end QFT.Wick
