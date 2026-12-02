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

# Covariant Riemann curvature tensor

Covariant Riemann curvature tensor with its algebraic symmetries and flat-space specialization.

## i. Overview

The Riemann curvature tensor measures spacetime curvature and geodesic (tidal) deviation; in flat
spacetime (`RiemannTensor.flat`), all curvature components vanish identically. In `n` dimensions
(with no metric signature fixed at this level), its all-covariant `(0, 4)` form `R_{ijkl}`
satisfies three defining algebraic symmetries: antisymmetry in the last pair, pair symmetry
`R_{ijkl} = R_{klij}`, and the first (algebraic) Bianchi identity. Antisymmetry in the first pair
(`RiemannTensor.skew_first`) follows from pair symmetry and last-pair antisymmetry, while
`RiemannTensor.pair_symm_of_skew` and `RiemannTensor.ofSkew` derive pair symmetry whenever both
index-pair antisymmetries and the first Bianchi identity hold.

## ii. Key results

- `RiemannTensor` : all-covariant `(0, 4)` Riemann tensor carrying antisymmetry in the last pair,
  pair symmetry, and the first Bianchi identity.
- `RiemannTensor.pair_symm_of_skew` : pair-exchange symmetry derived from first-pair antisymmetry,
  last-pair antisymmetry, and the first Bianchi identity.
- `RiemannTensor.ofSkew` : constructor deriving pair symmetry from antisymmetry in both pairs and
  the first Bianchi identity.
- `RiemannTensor.flat`, `RiemannTensor.flat_comp` : the flat curvature tensor.
- `RiemannTensor.skew_first` : antisymmetry in the first pair, proved from pair symmetry and
  antisymmetry in the last pair.
- `RiemannTensor.zero_of_repeated_first`, `RiemannTensor.zero_of_repeated_last`,
  `RiemannTensor.swap_mixed` : vanishing and mixed-swap identities.

## iii. Table of contents

- A. The covariant Riemann curvature tensor
  - A.1. Constructors and the flat curvature tensor
  - A.2. Algebraic symmetries and vanishing components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 11, Sec. 11.4 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The covariant Riemann curvature tensor

The algebraic symmetries of the covariant Riemann tensor `R_{ijkl}` are interdependent: last-pair
antisymmetry, pair-exchange symmetry, and the first Bianchi identity force antisymmetry in the
first pair, while antisymmetry in both index pairs together with the first Bianchi identity
implies pair-exchange symmetry (`RiemannTensor.ofSkew`).

-/

/-- All-covariant `(0, 4)` components of the Riemann curvature tensor in `n` dimensions. This
type represents the lowered covariant form `R_{ijkl}` (rather than the mixed `(1, 3)` tensor), so
last-pair antisymmetry, pair-exchange symmetry, and the first Bianchi identity are stated directly
on its components. -/
structure RiemannTensor (n : ℕ) where
  /-- Covariant component function `R_{ijkl}` in `n` dimensions. -/
  comp : Fin n → Fin n → Fin n → Fin n → ℝ
  /-- Antisymmetry in the last pair of indices: `R_{ijkl} = -R_{ijlk}`. -/
  skew_last : ∀ i j k l, comp i j k l = -comp i j l k
  /-- Symmetry under exchange of the first and second index pairs: `R_{ijkl} = R_{klij}`. -/
  pair_symm : ∀ i j k l, comp i j k l = comp k l i j
  /-- First (algebraic) Bianchi identity: `R_{ijkl} + R_{iklj} + R_{iljk} = 0`. -/
  first_bianchi : ∀ i j k l, comp i j k l + comp i k l j + comp i l j k = 0

namespace RiemannTensor

/-!

### A.1. Constructors and the flat curvature tensor

A covariant Riemann tensor may be built from antisymmetry in both index pairs together with the
first Bianchi identity, or specialized directly to the vanishing flat-spacetime tensor.

-/

/-- Derive pair-exchange symmetry `R_{ijkl} = R_{klij}` from antisymmetry in the first pair,
antisymmetry in the last pair, and the first Bianchi identity. -/
lemma pair_symm_of_skew {n : ℕ} (comp : Fin n → Fin n → Fin n → Fin n → ℝ)
    (skew_first : ∀ i j k l, comp i j k l = -comp j i k l)
    (skew_last : ∀ i j k l, comp i j k l = -comp i j l k)
    (first_bianchi : ∀ i j k l, comp i j k l + comp i k l j + comp i l j k = 0)
    (i j k l : Fin n) : comp i j k l = comp k l i j := by
  have h : (comp i j k l + comp i k l j + comp i l j k)
      - (comp j i k l + comp j k l i + comp j l i k)
      - (comp k l i j + comp k i j l + comp k j l i)
      + (comp l k i j + comp l i j k + comp l j k i) = 0 := by
    rw [first_bianchi i j k l, first_bianchi j i k l,
      first_bianchi k l i j, first_bianchi l k i j]
    ring
  rw [skew_first j i k l, skew_first l k i j,
    skew_last k i j l, skew_first k i l j,
    skew_first l i j k, skew_first k j l i,
    skew_last l j k i, skew_first l j i k] at h
  linarith

/-- Construct a covariant `RiemannTensor` from antisymmetry in both index pairs and the first
Bianchi identity, deriving pair symmetry `R_{ijkl} = R_{klij}` by cyclic summation. -/
def ofSkew {n : ℕ} (comp : Fin n → Fin n → Fin n → Fin n → ℝ)
    (skew_first : ∀ i j k l, comp i j k l = -comp j i k l)
    (skew_last : ∀ i j k l, comp i j k l = -comp i j l k)
    (first_bianchi : ∀ i j k l, comp i j k l + comp i k l j + comp i l j k = 0) :
    RiemannTensor n where
  comp := comp
  skew_last := skew_last
  pair_symm := pair_symm_of_skew comp skew_first skew_last first_bianchi
  first_bianchi := first_bianchi

/-- The flat curvature tensor with vanishing components. -/
def flat (n : ℕ) : RiemannTensor n where
  comp := fun _ _ _ _ => 0
  skew_last := by intro i j k l; ring
  pair_symm := by intro i j k l; rfl
  first_bianchi := by intro i j k l; ring

/-- Every component of the flat curvature tensor vanishes. -/
@[simp]
lemma flat_comp {n : ℕ} (i j k l : Fin n) : (flat n).comp i j k l = 0 := rfl

/-!

### A.2. Algebraic symmetries and vanishing components

The algebraic identities carried by a covariant Riemann tensor — antisymmetry in the last pair,
symmetry under exchange of the two pairs, and the first Bianchi identity — force antisymmetry in the
first pair and force every component with a repeated index to vanish.

-/

variable {n : ℕ} (R : RiemannTensor n)

/-- Two covariant Riemann tensors are equal when all of their covariant components agree. -/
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

/-- Antisymmetry in the first index pair (`R_{ijkl} = -R_{jikl}`), following from pair symmetry
and antisymmetry in the last pair. -/
lemma skew_first (i j k l : Fin n) : R.comp i j k l = -R.comp j i k l := by
  have h1 : R.comp j i k l = R.comp k l j i := R.pair_symm j i k l
  have h2 : R.comp k l j i = -R.comp k l i j := R.skew_last k l j i
  have h3 : R.comp k l i j = R.comp i j k l := R.pair_symm k l i j
  rw [h1, h2, h3]
  ring

/-- A component with repeated indices in the first pair vanishes (`R_{iikl} = 0`). -/
lemma zero_of_repeated_first (i k l : Fin n) : R.comp i i k l = 0 := by
  have h := R.skew_first i i k l
  linarith

/-- A component with repeated indices in the last pair vanishes (`R_{ijkk} = 0`). -/
lemma zero_of_repeated_last (i j k : Fin n) : R.comp i j k k = 0 := by
  have h := R.skew_last i j k k
  linarith

/-- Simultaneously swapping the two indices within the first pair and within the last pair
preserves every component (`R_{ijkl} = R_{jilk}`). -/
lemma swap_mixed (i j k l : Fin n) : R.comp i j k l = R.comp j i l k := by
  rw [R.skew_first i j k l, R.skew_last j i k l]
  ring

end RiemannTensor

end GeneralRelativity
