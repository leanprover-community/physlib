/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Quadratic.ModeMatrix

/-!
# Propagators of coupled scalar modes

Contract the oscillator index while keeping the second field and time fixed.

## i. Overview

A fixed oscillator row gives a constant linear combination of solutions.
Taking the row of a field at another time gives a Wightman column. For canonically
normalized modes, the two field orderings agree at equal times, while
a momentum insertion gives the canonical jump.

## ii. Key results

- `wightman` contracts the modes against a fixed field row. `timeOrdered` orders the two fields.
- `euler_wightman` proves the homogeneous equation in the first argument.
- `timeOrdered_continuousAt` glues the two field orderings at coincidence.
- `field_momentum_jump` computes the ordering difference with a momentum insertion.

## iii. Table of contents

- A. Contraction with a fixed row
- B. Field propagators and equal-time matching

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong
  Mixing](https://arxiv.org/html/2607.14891v2#S2), Sec. 2. [ref: wang2026]
-/

open Complex QFT.Wightman LinearHamiltonianSystem
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.Quadratic

/-!
## A. Contraction with a fixed row
-/

variable {ι : Type} [Fintype ι] {L : Action ι} {q v : ι → Path ι} {t : ℝ}

/-- Oscillator amplitudes of field i at time t. -/
def fieldRow (q : ι → Path ι) (t : ℝ) (i : ι) : Row ι := fun b => q b t i

/-- A trajectory obtained by contracting each field row against a fixed row. -/
def column (q : ι → Path ι) (u : Row ι) : Path ι := fun t i => modeSum (fieldRow q t i) u

lemma momentum_column (L : Action ι) (q v : ι → Path ι) (u : Row ι) (t : ℝ) (i : ι) :
    momentum L t (column q u t) (column v u t) i =
      modeSum (amplitudes L q v t (.inr i)) u := by
  simp only [momentum, column, fieldRow, modeSum, amplitudes, Sum.elim_inr,
    Finset.mul_sum, Finset.sum_mul, add_mul, mul_assoc, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

lemma force_column (L : Action ι) (q v : ι → Path ι) (u : Row ι) (t : ℝ) (i : ι) :
    force L t (column q u t) (column v u t) i =
      modeSum (fun b => force L t (q b t) (v b t) i) u := by
  simp only [force, column, fieldRow, modeSum, Finset.mul_sum, Finset.sum_mul,
    sub_mul, mul_assoc, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

lemma euler_column (h : ∀ b, Euler L (q b) (v b) t) (u : Row ι) :
    Euler L (column q u) (column v u) t := by
  have he b := (euler_iff _ _ _ _).mp (h b)
  rw [euler_iff]
  intro i
  constructor
  · exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun b s => q b s i * conj (u b)) fun b _ => ((he b i).1.mul_const _)
  · simp_rw [momentum_column, force_column]
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun b s => momentum L s (q b s) (v b s) i * conj (u b))
      fun b _ => (he b i).2.mul_const _

/-!
## B. Field propagators and equal-time matching
-/

/-- Greater Wightman function with second field j at time s. -/
def wightman (q : ι → Path ι) (s : ℝ) (j : ι) : Path ι := column q (fieldRow q s j)

lemma euler_wightman (h : ∀ b, Euler L (q b) (v b) t) (s : ℝ) (j : ι) :
    Euler L (wightman q s j) (column v (fieldRow q s j)) t :=
  euler_column h _

lemma wightman_equal_time (hc : Canonical L q v t) (i j : ι) :
    wightman q t j t i = wightman q t i t j := by
  apply sub_eq_zero.mp
  simpa [J] using! hc (.inl i) (.inl j)

/-- Time-ordered field contraction with no overall phase. -/
def timeOrdered (q : ι → Path ι) (s : ℝ) (j : ι) : Path ι :=
  fun t i => if s ≤ t then wightman q s j t i else wightman q t i s j

lemma timeOrdered_continuousAt (h : ∀ b, Euler L (q b) (v b) t)
    (hc : Canonical L q v t) (i j : ι) :
    ContinuousAt (fun s => timeOrdered q t j s i) t := by
  have hd := ((euler_wightman h t j i).1.continuousAt).tendsto
  have hr : ContinuousAt (fun s => wightman q s i t j) t := by
    simp only [wightman, column, modeSum_swap (fieldRow q _ i) (fieldRow q t j)]
    exact continuous_star.continuousAt.comp hd
  unfold ContinuousAt timeOrdered
  simp only [le_refl, ↓reduceIte]
  apply Filter.Tendsto.if' hd
  rw [wightman_equal_time hc i j]
  exact hr

/-- Field followed by momentum minus the opposite ordering. -/
lemma field_momentum_jump (hc : Canonical L q v t) (i j : ι) :
    column q (amplitudes L q v t (.inr j)) t i -
      momentum L t (wightman q t i t) (column v (fieldRow q t i) t) j =
      if i = j then I else 0 := by
  rw [wightman, momentum_column]
  simpa [J, Matrix.one_apply] using! hc (.inl i) (.inr j)

end QFT.Quadratic
