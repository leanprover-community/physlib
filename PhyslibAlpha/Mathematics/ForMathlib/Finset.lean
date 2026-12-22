/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Permutations and collapses of finite sums

Exchanging adjacent sums in a threefold or fourfold iterated sum, and collapsing a sum to its one
surviving term.

## i. Overview

A tensor computation contracts over several indices at once, and the order in which the results
suggest carrying them out is rarely the order in which the indices appear in the expressions.
`Finset.sum_comm` exchanges the two innermost sums of a nested sum; the results here record the
exchanges between the other adjacent pairs, so that each contraction can be rearranged without a
bespoke chain of rewrites. A contraction with the Kronecker delta produces a sum in which a single
term survives, and the results of Section B likewise move the surviving factor out of the sum
without an `if`-laden case split at the call site.

## ii. Key results

- `Finset.sum4_comm12`, `Finset.sum4_comm23`, `Finset.sum4_comm34` : exchange an adjacent pair of
  the four sums in `∑ a, ∑ b, ∑ c, ∑ d, f a b c d`.
- `Finset.sum3_comm12`, `Finset.sum3_comm23` : the same for three nested sums.
- `Finset.sum_ite_mul`, `Finset.sum_mul_ite`, `Finset.sum_ite_mul'` : the sum of a single switched
  on term, with the factor on either side of the summand, equals that factor times the surviving
  summand.

## iii. Table of contents

- A. Interchanges of adjacent sums
- B. Sums with a single surviving term

## iv. References

None: this file collects elementary reorderings of finite sums.
-/

@[expose] public section

namespace Finset

/-!

## A. Interchanges of adjacent sums

Each result is one or two applications of `Finset.sum_comm` under the agreed binders.

-/

/-- Exchange the first two of four nested sums. -/
lemma sum4_comm12 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := by
  rw [Finset.sum_comm]

/-- Exchange the second and third of four nested sums. -/
lemma sum4_comm23 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]

/-- Exchange the third and fourth of four nested sums. -/
lemma sum4_comm34 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]

/-- Exchange the first two of three nested sums. -/
lemma sum3_comm12 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ a, ∑ c, f a b c := by
  rw [Finset.sum_comm]

/-- Exchange the second and third of three nested sums. -/
lemma sum3_comm23 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]

/-!

## B. Sums with a single surviving term

An index equality inside a summand switches all but one term off. The three results below move a
factor through such a sum, and differ only in where the factor stands and in the direction the
equality is written: the unprimed ones read `b = l` as Mathlib's `Finset.sum_ite_eq` does, and the
primed one reads `l = b` as `Finset.sum_ite_eq'` does.

-/

/-- A sum in which a single term survives, with the factor on the left and the index equality read
`b = l`: `∑_l (if b = l then a else 0) * Y l = a * Y b`. -/
lemma sum_ite_mul {ι M : Type*} [Fintype ι] [DecidableEq ι] [Semiring M]
    (b : ι) (a : M) (Y : ι → M) :
    (∑ l, (if b = l then a else 0) * Y l) = a * Y b := by
  have h : (∑ l, (if b = l then a else 0) * Y l)
      = ∑ l, (if b = l then a * Y l else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases eq_or_ne b l with rfl | hbl
    · simp
    · simp [hbl]
  rw [h]
  exact (Finset.sum_ite_eq Finset.univ b (fun l => a * Y l)).trans
    (ite_eq_left (Finset.mem_univ b))

/-- A sum in which a single term survives, with the factor on the right: the mirror image of
`Finset.sum_ite_mul` under commutativity of multiplication,
`∑_l Y l * (if l = b then a else 0) = Y b * a`. -/
lemma sum_mul_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [Semiring M]
    (b : ι) (a : M) (Y : ι → M) :
    (∑ l, Y l * (if l = b then a else 0)) = Y b * a := by
  have h : (∑ l, Y l * (if l = b then a else 0))
      = ∑ l, (if b = l then Y l * a else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases eq_or_ne l b with rfl | hbl
    · simp
    · simp [hbl, Ne.symm hbl]
  rw [h]
  exact (Finset.sum_ite_eq Finset.univ b (fun l => Y l * a)).trans
    (ite_eq_left (Finset.mem_univ b))

/-- A sum in which a single term survives, with the factor on the left and the index equality read
`l = b` as in Mathlib's `Finset.sum_ite_eq'`; the primed version of `Finset.sum_ite_mul`. -/
lemma sum_ite_mul' {ι M : Type*} [Fintype ι] [DecidableEq ι] [Semiring M]
    (b : ι) (a : M) (Y : ι → M) :
    (∑ l, (if l = b then a else 0) * Y l) = a * Y b := by
  have h : (∑ l, (if l = b then a else 0) * Y l)
      = ∑ l, (if b = l then a else 0) * Y l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (if l = b then a else 0) = (if b = l then a else 0) from if_congr eq_comm rfl rfl]
  rw [h]
  exact sum_ite_mul b a Y

end Finset
