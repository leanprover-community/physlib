/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Algebraic Riemann curvature tensor

Covariant Riemann curvature tensor with its algebraic symmetries and flat-space specialization.

## i. Overview

In `n` dimensions (with no metric signature fixed at this algebraic level), the covariant Riemann
tensor `R_{ijkl}` satisfies three defining symmetries: antisymmetry in the last pair, pair
symmetry `R_{ijkl} = R_{klij}`, and the first (algebraic) Bianchi identity. Antisymmetry in the
first pair (`RiemannTensor.skew_first`) follows from pair symmetry and last-pair antisymmetry, while
`RiemannTensor.ofSkew` builds a Riemann tensor when both index-pair antisymmetries and the first
Bianchi identity are known. The flat curvature tensor (`RiemannTensor.flat`) provides the
zero-curvature model.

## ii. Key results

- `RiemannTensor` : covariant Riemann tensor carrying antisymmetry in the last pair, pair
  symmetry, and the first Bianchi identity.
- `RiemannTensor.skew_first` : antisymmetry in the first pair, proved from pair symmetry and
  antisymmetry in the last pair.
- `RiemannTensor.ofSkew` : constructor deriving pair symmetry from first-pair antisymmetry,
  last-pair antisymmetry, and the first Bianchi identity.
- `RiemannTensor.zero_of_repeated_first`, `RiemannTensor.zero_of_repeated_last`,
  `RiemannTensor.swap_mixed` : vanishing and mixed-swap identities.
- `RiemannTensor.flat`, `RiemannTensor.flat_comp` : the flat curvature tensor.

## iii. Table of contents

- A. The Riemann curvature tensor
  - A.1. Algebraic symmetries and vanishing components
  - A.2. The flat curvature tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 11, Sec. 11.4 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The Riemann curvature tensor

Taking last-pair antisymmetry, pair-exchange symmetry, and the first Bianchi identity as the
defining fields mirrors the symmetry group of `R_{ijkl}` directly and yields first-pair
antisymmetry immediately; when first-pair antisymmetry is derived first from geometry instead,
`RiemannTensor.ofSkew` recovers pair symmetry from the first Bianchi identity.

-/

/-- Covariant components of the Riemann tensor in `n` dimensions with its algebraic symmetries.
`bianchi` is the first (algebraic) Bianchi identity `R_{ijkl} + R_{iklj} + R_{iljk} = 0`. -/
structure RiemannTensor (n : ℕ) where
  /-- Covariant component function `R_{ijkl}` in `n` dimensions. -/
  comp : Fin n → Fin n → Fin n → Fin n → ℝ
  /-- Antisymmetry in the last pair of indices: `R_{ijkl} = -R_{ijlk}`. -/
  skew_last : ∀ i j k l, comp i j k l = -comp i j l k
  /-- Symmetry under exchange of the first and second index pairs: `R_{ijkl} = R_{klij}`. -/
  pair_symm : ∀ i j k l, comp i j k l = comp k l i j
  /-- First (algebraic) Bianchi identity: `R_{ijkl} + R_{iklj} + R_{iljk} = 0`. -/
  bianchi : ∀ i j k l, comp i j k l + comp i k l j + comp i l j k = 0

namespace RiemannTensor

/-!

### A.1. Algebraic symmetries and vanishing components

The algebraic identities carried by a curvature tensor — antisymmetry in the last pair, symmetry
under exchange of the two pairs, and the first Bianchi identity — force antisymmetry in the first
pair and force every component with a repeated index to vanish.

-/

variable {n : ℕ} (R : RiemannTensor n)

/-- Two algebraic Riemann tensors are equal when all of their covariant components agree. -/
@[ext] lemma ext {R S : RiemannTensor n}
    (h : ∀ i j k l, R.comp i j k l = S.comp i j k l) : R = S := by
  cases R with
  | mk c1 s1 p1 b1 =>
  cases S with
  | mk c2 s2 p2 b2 =>
  have hc : c1 = c2 :=
    funext fun i => funext fun j => funext fun k => funext fun l => h i j k l
  subst hc
  rfl

/-- Construct an algebraic `RiemannTensor` from antisymmetry in both index pairs and the first
Bianchi identity, deriving pair symmetry `R_{ijkl} = R_{klij}` by cyclic summation. -/
def ofSkew (comp : Fin n → Fin n → Fin n → Fin n → ℝ)
    (skew_first : ∀ i j k l, comp i j k l = -comp j i k l)
    (skew_last : ∀ i j k l, comp i j k l = -comp i j l k)
    (bianchi : ∀ i j k l, comp i j k l + comp i k l j + comp i l j k = 0) :
    RiemannTensor n where
  comp := comp
  skew_last := skew_last
  pair_symm := fun i j k l => by
    have e1 := bianchi i j k l
    have e2 := bianchi j i k l
    have e3 := bianchi k l i j
    have e4 := bianchi l k i j
    linarith [e1, e2, e3, e4, skew_first j i k l, skew_first l k i j,
      skew_last k i j l, skew_first k i l j, skew_first l i j k,
      skew_first k j l i, skew_first l j k i, skew_last j l k i]
  bianchi := bianchi

/-- Antisymmetry in the first index pair (`R_{ijkl} = -R_{jikl}`), following from pair symmetry
and antisymmetry in the last pair. -/
lemma skew_first (i j k l : Fin n) : R.comp i j k l = -R.comp j i k l := by
  have h1 : R.comp j i k l = R.comp k l j i := R.pair_symm j i k l
  have h2 : R.comp k l j i = -R.comp k l i j := R.skew_last k l j i
  have h3 : R.comp k l i j = R.comp i j k l := R.pair_symm k l i j
  rw [h1, h2, h3]
  ring

/-- A component with a repeated first pair index vanishes. -/
lemma zero_of_repeated_first (i k l : Fin n) : R.comp i i k l = 0 := by
  have h := R.skew_first i i k l
  linarith

/-- A component with a repeated last pair index vanishes. -/
lemma zero_of_repeated_last (i j k : Fin n) : R.comp i j k k = 0 := by
  have h := R.skew_last i j k k
  linarith

/-- Swapping one index in each antisymmetric pair preserves the component. -/
lemma swap_mixed (i j k l : Fin n) : R.comp i j k l = R.comp j i l k := by
  rw [R.skew_first i j k l, R.skew_last j i k l]
  ring

/-!

### A.2. The flat curvature tensor

The zero element of `RiemannTensor n` represents a flat spacetime in which all curvature
components vanish.

-/

/-- The flat curvature tensor with vanishing components. -/
def flat (n : ℕ) : RiemannTensor n where
  comp := fun _ _ _ _ => 0
  skew_last := by intro i j k l; ring
  pair_symm := by intro i j k l; rfl
  bianchi := by intro i j k l; ring

/-- Every component of `flat n` vanishes: `(flat n).comp i j k l = 0`. -/
@[simp]
lemma flat_comp (i j k l : Fin n) : (flat n).comp i j k l = 0 := rfl

end RiemannTensor

end GeneralRelativity
