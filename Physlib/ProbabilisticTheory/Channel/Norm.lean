/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Basic
public import Physlib.ProbabilisticTheory.OrderUnit.Archimedean
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Channels are contractions

Unital positive linear maps are contractions with respect to the order-unit norm and are
therefore continuous.

## i. Overview

An observable lies between the positive and negative multiples of the certain outcome set by
its order-unit norm. A channel preserves both inequalities and the certain outcome, so the
same bound holds for its image. Conversely every linear contraction that preserves the certain
outcome is a channel.

## ii. Key results

- `Channel.norm_apply_le`: Channels are contractions.
- `Channel.continuous`: Channels are continuous.
- `Channel.toContinuousLinearMap`: Channels as continuous linear maps.
- `Channel.ofContraction`: Contractions that preserve the certain outcome are channels.
- `Channel.instMetricSpace`: The distance between channels.

## iii. Table of contents

- A. Contractivity and continuity
- B. Contractions are channels
- C. The distance between channels

## iv. References

-/

@[expose] public section

open ProbabilisticTheory

/-! ## A. Contractivity and continuity -/

namespace Channel

variable {P Q : ProbabilisticTheory}

/-- Unital positive linear maps are contractions for the order-unit norm. -/
lemma orderUnitNorm_apply_le (T : Channel P Q) (x : P.Observables) :
    orderUnitNorm (T x) ≤ orderUnitNorm x := by
  apply orderUnitNorm_le
  refine ⟨orderUnitNorm_nonneg x, ?_, ?_⟩
  · simpa using OrderHomClass.mono T (neg_orderUnitNorm_smul_one_le x)
  · simpa using OrderHomClass.mono T (le_orderUnitNorm_smul_one x)

/-- Unital positive linear maps are contractions for the norm. -/
lemma norm_apply_le (T : Channel P Q) (x : P.Observables) : ‖T x‖ ≤ ‖x‖ :=
  T.orderUnitNorm_apply_le x

/-- Unital positive linear maps are continuous. -/
@[continuity, fun_prop]
lemma continuous (T : Channel P Q) : Continuous T :=
  AddMonoidHomClass.continuous_of_bound T 1 (by simpa using T.norm_apply_le)

/-- A unital positive linear map regarded as a continuous linear map. -/
noncomputable def toContinuousLinearMap (T : Channel P Q) : P.Observables →L[ℝ] Q.Observables :=
  ⟨T.toLinearMap, T.continuous⟩

@[simp] lemma toContinuousLinearMap_apply (T : Channel P Q) (x : P.Observables) :
    T.toContinuousLinearMap x = T x := rfl

/-! ## B. Contractions are channels -/

/-- A linear contraction that preserves the certain outcome is a channel. -/
def ofContraction (T : P.Observables →ₗ[ℝ] Q.Observables) (hT : ∀ A, ‖T A‖ ≤ ‖A‖)
    (hone : T 1 = 1) : Channel P Q :=
  .ofLinearMap T (by
    intro A hA
    have h : ‖‖A‖ • (1 : P.Observables) - A‖ ≤ ‖A‖ := by
      refine orderUnitNorm_le ⟨norm_nonneg A, ?_, sub_le_self _ hA⟩
      rw [neg_le_sub_iff_le_add]
      exact (le_orderUnitNorm_smul_one A).trans
        (le_add_of_nonneg_right (smul_nonneg (norm_nonneg A) one_nonneg))
    have h' := (le_orderUnitNorm_smul_one (T (‖A‖ • 1 - A))).trans
      (smul_le_smul_of_nonneg_right ((hT _).trans h) one_nonneg)
    simpa [hone] using h') hone

/-! ## C. The distance between channels -/

/-- A channel is determined by its continuous linear map. -/
lemma toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : Channel P Q → P.Observables →L[ℝ] Q.Observables) :=
  fun _ _ h ↦ Channel.ext fun A ↦ congrArg (· A) h

/-- The distance between two channels is the operator norm of their difference. -/
noncomputable instance instMetricSpace : MetricSpace (Channel P Q) :=
  .induced toContinuousLinearMap toContinuousLinearMap_injective inferInstance

/-- The distance between channels in terms of their continuous linear maps. -/
lemma dist_eq_norm (T T' : Channel P Q) :
    dist T T' = ‖T.toContinuousLinearMap - T'.toContinuousLinearMap‖ :=
  _root_.dist_eq_norm T.toContinuousLinearMap T'.toContinuousLinearMap

/-- The distance between two channels is the largest difference of their outputs on observables of
norm at most `1`. -/
lemma dist_eq_iSup (T T' : Channel P Q) :
    dist T T' = ⨆ A : {A : P.Observables // orderUnitNorm A ≤ 1}, orderUnitNorm (T A - T' A) := by
  rw [dist_eq_norm, ← ContinuousLinearMap.sSup_unitClosedBall_eq_norm, sSup_image']
  exact (Equiv.subtypeEquivRight fun A ↦ mem_closedBall_zero_iff).iSup_congr fun _ ↦ rfl

/-- Two channels have at most the distance `2`. -/
lemma dist_le_two (T T' : Channel P Q) : dist T T' ≤ 2 := by
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun A ↦ (norm_sub_le _ _).trans ?_
  exact (add_le_add (T.norm_apply_le A) (T'.norm_apply_le A)).trans_eq (two_mul _).symm

end Channel
