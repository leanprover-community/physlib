/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Contour
public import PhyslibAlpha.QFT.Wick.Graph

/-!
# Contour kernels for labelled Wick graphs

Assign a contour propagator to each boundary and internal edge.

## i. Overview

The Wick word places observables before interaction fields. A boundary kernel
is supplied in vertex-observable order, so we reverse its raw pair before
ordering the two operators on the contour. Momentum routing can use the graph
and the index of a line, even for parallel lines.

## ii. Key results

- `Kernel` supplies the boundary and bulk pairs for a labelled graph.
- `Kernel.edge` orders one pair and `Kernel.product` multiplies the factors over the graph.
- `Kernel.boundary_value` fixes the external fermion convention.

## iii. Table of contents

- A. Kernels in Wick word order

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3, for the scalar conventions. [ref: chen2017]
-/

@[expose] public noncomputable section
namespace QFT.InIn
open QFT.Wick

variable {α : Type} {n : ℕ}

/-!
## A. Kernels in Wick word order
-/

/-- Raw pairs at fixed momenta. Each label may include species, component and derivatives. -/
@[ext] structure Kernel (α : Type) (n : ℕ) where
  /-- Physical time as a function of the insertion coordinate. -/
  time : ℝ → ℝ
  /-- The index is the external slot. Field labels are observable then vertex.
  The returned greater value is vertex first. -/
  boundary : ℕ → α → α → ℝ → Pair
  /-- The zero-based edge index counts all lines, including boundary lines.
  The greater value follows increasing slot order in the Wick word. -/
  bulk : Graph α n → ℕ → Fin n → Fin n → α → α → ℝ → ℝ → Pair

/-- Evaluate a line in a word with the external positions first. -/
def Kernel.edge (K : Kernel α n) (odd : α → Bool) (G : Graph α n) (b : Fin n → Branch)
    (t : Fin n → ℝ) : ℕ → Edge α n → ℂ
  | _, .boundary i v f g =>
    contourPropagator (odd f && odd g) .first .forward (b v) (K.boundary i f g (t v)).reverse
  | j, .bulk v u f g =>
    contourPropagator (odd f && odd g) (.ofTimes (K.time (t v)) (K.time (t u))) (b v) (b u)
      (K.bulk G j v u f g (t v) (t u))

/-- A backward insertion crosses the external field. A forward insertion does not. -/
lemma Kernel.boundary_value (K : Kernel α n) (odd : α → Bool) (G : Graph α n)
    (b : Fin n → Branch) (t : Fin n → ℝ) (j i : ℕ) (v : Fin n) (f g : α) :
    K.edge odd G b t j (.boundary i v f g) =
      let P := K.boundary i f g (t v)
      if (b v).isForward then P.lesser else if odd f && odd g then -P.greater else P.greater := by
  simp only [edge, contourPropagator, gradedPropagator]
  cases (b v).isForward <;> rfl

/-- The line product preserves the position of repeated edges. -/
def Kernel.product (K : Kernel α n) (odd : α → Bool) (G : Graph α n)
    (b : Fin n → Branch) (t : Fin n → ℝ) : ℂ :=
  (G.mapIdx (K.edge odd G b t)).prod

/-- An empty graph has unit contraction weight. -/
@[simp] lemma Kernel.product_nil (K : Kernel α n) (odd : α → Bool)
    (b : Fin n → Branch) (t : Fin n → ℝ) : K.product odd [] b t = 1 := rfl

/-- A graph with a single line evaluates the kernel at index zero. -/
@[simp] lemma Kernel.product_singleton (K : Kernel α n) (odd : α → Bool)
    (b : Fin n → Branch) (t : Fin n → ℝ) (e : Edge α n) :
    K.product odd [e] b t = K.edge odd [e] b t 0 e := by
  simp [product]

end QFT.InIn
