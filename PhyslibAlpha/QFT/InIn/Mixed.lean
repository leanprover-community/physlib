/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Contour

/-!
# Mixed propagators

Integrate one two-branch insertion at an open vertex.

## i. Overview

The integration kernel keeps the branch at each endpoint explicit.
The measure can include a real regulator.

## ii. Key results

- `mixed_flip` proves conjugacy of the two open amplitudes when reversing
  both branch labels conjugates the kernel.

## iii. Table of contents

- A. Branch sum at a single insertion

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Branch sum at a single insertion
-/

/-- Interaction at the central vertex with its Lagrangian coupling. -/
abbrev Center := Bool → ℝ → ℂ

/-- Mixed propagator of one leg at fixed central branch and time.
The first branch belongs to the central vertex and the second to the leaf. -/
def mixed (ν : Measure ℝ) (K : Bool → Bool → ℝ → ℝ → ℂ) (a : Bool) (x : ℝ) :=
  ∑ b : Bool, ∫ t, phase b * K a b x t ∂ν

/-- Conjugacy of the mixed leg follows by changing the summed branch. -/
lemma mixed_flip (ν : Measure ℝ) (K : Bool → Bool → ℝ → ℝ → ℂ)
    (h : ∀ b x t, K false (!b) x t = conj (K true b x t)) (x : ℝ) :
    mixed ν K false x = conj (mixed ν K true x) := by
  have h₁ := h true x
  have h₂ := h false x
  simp only [Bool.not_true] at h₁
  simp only [Bool.not_false] at h₂
  simp only [mixed, Fintype.sum_bool, h₁, h₂, phase, ite_true, Bool.false_eq_true, ite_false,
    map_add, ← integral_conj, map_mul, map_neg, conj_I, neg_neg, add_comm]

namespace Contour

/-- Local vertex without the contour phase. -/
abbrev Center := Branch → ℝ → ℂ

/-- Two-endpoint kernel with its two branch labels preceding both times. -/
abbrev Line := Branch → Branch → ℝ → ℝ → ℂ

/-- Scalar contour contraction with a user-specified physical time prescription. -/
def scalarLine (order : ℝ → ℝ → TimeOrder) (P : ℝ → ℝ → Pair) : Line :=
  fun a b x y => contourPropagator false (order x y) a b (P x y)

/-- Reversing both branches conjugates a neutral scalar line at fixed physical order. -/
lemma scalarLine_flip (order : ℝ → ℝ → TimeOrder) (G : ℝ → ℝ → ℂ)
    (a b : Branch) (x y : ℝ) :
    scalarLine order (fun t s => ⟨G t s, conj (G t s)⟩) a.flip b.flip x y =
      conj (scalarLine order (fun t s => ⟨G t s, conj (G t s)⟩) a b x y) :=
  propagator_flip (order x y).firstLater a.isForward b.isForward (G x y)

/-- Integrate the second endpoint and sum its two branches. -/
def mixed (ν : Measure ℝ) (K : Line) : Center :=
  fun a x => ∑ b : Branch, ∫ t, b.phase * K a b x t ∂ν

/-- Reindex the summed branch in the original scalar table. -/
lemma mixed_eq (ν : Measure ℝ) (K : Line) (a : Branch) (x : ℝ) :
    mixed ν K a x = InIn.mixed ν (fun i j => K ⟨i⟩ ⟨j⟩) a.isForward x := by
  rw [mixed, Branch.sum_eq, InIn.mixed, Fintype.sum_bool]
  rfl

/-- Simultaneous branch reversal of a leaf kernel conjugates the dressed leg. -/
lemma mixed_flip (ν : Measure ℝ) (K : Line)
    (h : ∀ b x t, K .backward b.flip x t = conj (K .forward b x t)) (x : ℝ) :
    mixed ν K .backward x = conj (mixed ν K .forward x) := by
  rw [mixed_eq, mixed_eq]
  exact InIn.mixed_flip ν _ (fun b => h ⟨b⟩) x

end Contour

end QFT.InIn
