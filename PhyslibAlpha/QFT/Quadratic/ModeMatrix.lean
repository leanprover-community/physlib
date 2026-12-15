/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.LinearHamiltonianSystem
public import PhyslibAlpha.QFT.Quadratic.Canonical
public import PhyslibAlpha.QFT.Wightman
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Canonical commutators for mode matrices

Propagate all field and momentum commutators from a single initial time.

## i. Overview

Rows are fields or canonical momenta. Columns run over oscillators, followed
by their conjugates. The two sets have the same size for independent real
bosonic degrees of freedom. On an open interval with real coefficients,
the conjugate modes solve the same equations throughout the interval.

## ii. Key results

- `RealAt` states the reality condition on the quadratic coefficients.
- `frame` collects mode columns and their conjugates. `Canonical` specifies the commutators.
- `frame_pair` expresses the column Gram matrix through the conserved pairing.
- `canonical_iff` identifies the row commutators with the column normalization.
- `canonical_at` transports the equal-time commutators.

## iii. Table of contents

- A. Real actions
- B. Modes and commutators
- C. Preservation

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong
  Mixing](https://arxiv.org/html/2607.14891v2#S2), Sec. 2. [ref: wang2026]
-/

open Complex LinearHamiltonianSystem
open Matrix hiding J
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.Quadratic

/-!
## A. Real actions
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Action ι}

/-- Reality of the quadratic coefficients at a given time. -/
def RealAt (L : Action ι) (t : ℝ) : Prop :=
  ∀ i j, conj (L.K t i j) = L.K t i j ∧ conj (L.B t i j) = L.B t i j ∧
    conj (L.Ω t i j) = L.Ω t i j

/-- Conjugate trajectory. -/
def bar (q : Path ι) : Path ι := fun t i => conj (q t i)

omit [DecidableEq ι] in
lemma momentum_bar (q v : Path ι) {t : ℝ} (hr : RealAt L t) (i : ι) :
    momentum L t (bar q t) (bar v t) i = conj (momentum L t (q t) (v t) i) := by
  simp only [momentum, bar, map_sum, map_add, map_mul, (hr _ _).1, (hr _ _).2.1]

lemma euler_bar {q v : Path ι} {t : ℝ} (hr : ∀ᶠ s in nhds t, RealAt L s)
    (h : Euler L q v t) : Euler L (bar q) (bar v) t := by
  rw [euler_iff] at h ⊢
  intro i
  have d := (h i).2.star
  refine ⟨(h i).1.star, ?_⟩
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · have he := hr.self_of_nhds
    simp only [force, bar, star_def, map_sum, map_mul, map_sub, (he _ _).2.1, (he _ _).2.2]
  · exact hr.mono fun s hs => momentum_bar q v hs i

/-!
## B. Modes and commutators
-/

/-- Add the negative-frequency columns. -/
def extend (q : ι → Path ι) : (ι ⊕ ι) → Path ι := Sum.elim q (fun b => bar (q b))

/-- Row of field or momentum amplitudes over the oscillator index. -/
def amplitudes (L : Action ι) (q v : ι → Path ι) (t : ℝ) (i : ι ⊕ ι) : Row ι :=
  fun b => Sum.elim (q b t) (momentum L t (q b t) (v b t)) i

/-- The square frame in phase space. -/
def frame (L : Action ι) (q v : ι → Path ι) (t : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.of fun i b => Sum.elim (extend q b t)
    (momentum L t (extend q b t) (extend v b t)) i

/-- The q-q and p-p commutators vanish. The q-p commutator is i times the identity. -/
def Canonical (L : Action ι) (q v : ι → Path ι) (t : ℝ) : Prop :=
  ∀ i j, Wightman.modeSum (amplitudes L q v t i) (amplitudes L q v t j) -
    Wightman.modeSum (amplitudes L q v t j) (amplitudes L q v t i) = I * J ι i j

lemma frame_pair (L : Action ι) (q v : ι → Path ι) (t : ℝ) (a b : ι ⊕ ι) :
    ((frame L q v t)ᵀ * J ι * frame L q v t) a b =
    wronskian L (extend q a) (extend v a) (extend q b) (extend v b) t := by
  rw [mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_sum_type, J, frame, Matrix.one_apply, wronskian,
    Function.swap, Finset.sum_add_distrib, sub_eq_add_neg, mul_comm]

lemma canonical_iff {t : ℝ} (hr : RealAt L t) (q v : ι → Path ι) :
    Canonical L q v t ↔ (frame L q v t)ᵀ * J ι * frame L q v t = I • J ι := by
  rw [transpose_iff, ← Matrix.ext_iff]
  have hc (i : ι ⊕ ι) (b : ι) :
      frame L q v t i (.inr b) = conj (amplitudes L q v t i b) := by
    cases i
    · rfl
    · exact momentum_bar (q b) (v b) hr _
  have hu (i : ι ⊕ ι) (b : ι) : frame L q v t i (.inl b) = amplitudes L q v t i b := rfl
  simp [Canonical, Matrix.mul_apply, Fintype.sum_sum_type, J, Matrix.one_apply,
    hu, hc, Wightman.modeSum, mul_comm, sub_eq_add_neg, smul_eq_mul, add_comm]

/-!
## C. Preservation
-/

lemma canonical_at {q v : ι → Path ι} {s : Set ℝ} (hs : Convex ℝ s) (ho : IsOpen s)
    (hr : ∀ t ∈ s, RealAt L t) (h : ∀ b t, t ∈ s → Euler L (q b) (v b) t)
    {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) (hc : Canonical L q v a) : Canonical L q v t := by
  have he (b : ι ⊕ ι) (x : ℝ) (hx : x ∈ s) : Euler L (extend q b) (extend v b) x := by
    cases b with
    | inl b => exact h b x hx
    | inr b => exact euler_bar (Filter.eventually_of_mem (ho.mem_nhds hx) hr) (h b x hx)
  rw [canonical_iff (hr _ ha)] at hc
  rw [canonical_iff (hr _ ht), ← hc]
  ext i j : 1
  rw [frame_pair, frame_pair]
  exact wronskian_eq hs (he i) (he j) ht ha

end QFT.Quadratic
