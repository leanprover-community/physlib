/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Norm
public import Physlib.ProbabilisticTheory.State.Basic
public import Physlib.ProbabilisticTheory.Effect.Metric
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The metric space of states

The operator-norm distance between states and their distance to the set of pure states.

## i. Overview

A state is just a positive linear functional — no continuity is assumed. It turns out to be
automatically bounded: `|ω A| ≤ ‖A‖`. Physically, a state can never predict
an expectation value bigger than what the observable itself can read.

The distance between two states is the largest difference of their expectation values on observables
with values between `-1` and `1`. The distance to the set of pure states vanishes for pure states.

## ii. Key results

- `ProbabilisticTheory.State.abs_apply_le_orderUnitNorm` : a state's values are bounded by the
  order-unit norm.
- `ProbabilisticTheory.State.dist_eq_iSup` : the distance between two states is the largest
  difference of their expectation values.
- `ProbabilisticTheory.State.distToPure` : a state's infimum distance to the set of pure states.

## iii. Table of contents

- A. States are bounded by the order-unit norm
- B. The distance between states
- C. Distance to pure states

## iv. References

-/

@[expose] public section

open ProbabilisticTheory

open Effect

namespace ProbabilisticTheory.State

variable {P : ProbabilisticTheory}

/-!

## A. States are bounded by the order-unit norm

-/

/-- A state takes values at most `1` on observables bounded by the unit. -/
lemma apply_le_one (ω : P.State) {A : P.Observables} (hA : A ≤ 1) : ω A ≤ 1 :=
  (OrderHomClass.mono ω hA).trans_eq (map_one ω)

/-- A state never overshoots the order-unit norm. -/
lemma apply_le_orderUnitNorm (ω : P.State) (A : P.Observables) : ω A ≤ orderUnitNorm A := by
  simpa using OrderHomClass.mono ω (le_orderUnitNorm_smul_one A)

/-- A state's values are bounded by the order-unit norm in both directions. -/
lemma abs_apply_le_orderUnitNorm (ω : P.State) (A : P.Observables) : |ω A| ≤ orderUnitNorm A := by
  exact abs_le.mpr ⟨neg_le.mp (by simpa using apply_le_orderUnitNorm ω (-A)),
    apply_le_orderUnitNorm ω A⟩

/-!

## B. The distance between states

-/

/-- The order-unit norm of a real number is its absolute value. -/
@[simp]
lemma _root_.ProbabilisticTheory.orderUnitNorm_real (r : real.Observables) :
    orderUnitNorm r = |r| :=
  eq_of_forall_ge_iff fun c ↦ by
    rw [orderUnitNorm_le_iff, abs_le]
    simpa using fun h₁ h₂ ↦ (by linarith : (0 : ℝ) ≤ c)

/-- The distance between two states is the largest difference of their expectation values on
observables of norm at most `1`. -/
lemma dist_eq_iSup (ω φ : P.State) :
    dist ω φ = ⨆ A : {A : P.Observables // orderUnitNorm A ≤ 1}, |ω A - φ A| :=
  (Channel.dist_eq_iSup ω φ).trans (iSup_congr fun _ ↦ orderUnitNorm_real _)

/-- A state's value at a doubled, re-centered effect (`effectEquiv`) is twice its value at
the effect, minus one. -/
lemma apply_effectEquiv (ψ : P.State) (e : P.Effect) :
    ψ (effectEquiv e) = 2 * ψ e - 1 := by
  simp [effectEquiv]

/-!

## C. Distance to pure states

-/

/-- The infimum distance to the set of pure states, using `Metric.infDist`. -/
noncomputable def distToPure (ω : P.State) : ℝ :=
  Metric.infDist ω {φ : P.State | IsPure φ}

/-- The distance to the set of pure states is nonnegative. -/
lemma distToPure_nonneg (ω : P.State) : 0 ≤ distToPure ω :=
  Metric.infDist_nonneg

/-- A pure state is at distance `0` from the set of pure states. -/
lemma distToPure_eq_zero_of_isPure {ω : P.State} (h : IsPure ω) : distToPure ω = 0 :=
  Metric.infDist_zero_of_mem h

end ProbabilisticTheory.State
