/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import PhyslibAlpha.QFT.Wick.Graph

/-!
# Real scalar graph rules

Apply the labelled Wick enumerator to scalar interactions.

## i. Overview

A scalar field has a species and a number of time derivatives. Contractions
are diagonal in species. Independent species can have different mode functions.

## ii. Key results

- `word` extracts ordered field positions.
- `loopGraphs` specializes graph generation to a diagonal scalar basis.

## iii. Table of contents

- A. Interaction monomials
- B. Scalar contractions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Scalar

/-!
## A. Interaction monomials
-/

/-- A real scalar field species with a nonnegative number of time derivatives. -/
structure Field where
  /-- Label in the diagonal free-field basis. -/
  species : ℕ
  /-- Number of time derivatives acting on this factor. -/
  derivatives : ℕ := 0
  deriving DecidableEq, Repr

/-- An interaction density. The signed coefficient includes the scale factor
and any factorial in the Lagrangian, before the contour phase. -/
structure Monomial where
  /-- One field for every slot of the monomial. -/
  fields : List Field
  /-- Real signed weight in the chosen time coordinate. -/
  coefficient : ℝ → ℝ

/-- The density c(t) φⁿ/n! for one field, possibly differentiated. -/
noncomputable def power (n : ℕ) (φ : Field) (c : ℝ → ℝ) : Monomial :=
  ⟨List.replicate n φ, fun t => c t / n.factorial⟩

variable {n : ℕ}

/-!
## B. Scalar contractions
-/

/-- Scalar line with species and derivative labels. -/
abbrev Edge := Wick.Edge Field

/-- Labelled graph in the scalar sector. -/
abbrev Graph := Wick.Graph Field

/-- The field list of the scalar insertions, without the coefficient functions. -/
def word (ext : List Field) (V : Fin n → Monomial) : Wick.Word Field n :=
  Wick.word ext (fun v => (V v).fields)

/-- Derivatives act on the contracted propagator without changing species. -/
def sameSpecies (f g : Field) := decide (f.species = g.species)

/-- Connected tree contractions in the scalar basis. -/
def trees (w : Wick.Word Field n) := Wick.trees sameSpecies w

/-- Graphs with a prescribed number of loops. -/
def loopGraphs (ℓ : ℕ) (w : Wick.Word Field n) := Wick.loopGraphs sameSpecies ℓ w

/-- All connected tree terms of a given Wick word. -/
def graphs (w : Wick.Word Field n) := loopGraphs 0 w

/-- Enumerate the allowed pairings before imposing the tree condition. -/
lemma graphs_eq_map_filter (w : Wick.Word Field n) :
    graphs w = ((Wick.pairings (Wick.compatible sameSpecies w)).filter
      (Wick.atLoopOrder 0 w)).map (Wick.graph w) := rfl

lemma length_graphs (w : Wick.Word Field n) : (graphs w).length = (trees w).length :=
  Wick.length_graphs sameSpecies w

end QFT.Scalar
