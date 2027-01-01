/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Basic
public import Physlib.ProbabilisticTheory.OrderUnit.Archimedean
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Operator.Extend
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
- `Channel.ofDense`: A contraction on a dense set of observables extends to a channel.

## iii. Table of contents

- A. Contractivity and continuity
- B. Contractions are channels

## iv. References

-/

@[expose] public section

open ProbabilisticTheory

/-! ## A. Contractivity and continuity -/

namespace Channel

variable {P Q : ProbabilisticTheory} {V : Type*} [AddCommGroup V] [Module ℝ V] [One V]
  {e : V →ₗ[ℝ] P.Observables} {f : V →ₗ[ℝ] Q.Observables}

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

/-- A contraction `f` that is only defined on a dense set of observables, embedded by `e`, extends
to a channel. -/
noncomputable def ofDense [CompleteSpace Q.Observables] (he : DenseRange e)
    (hf : ∀ v, ‖f v‖ ≤ ‖e v‖) (he1 : e 1 = 1) (hf1 : f 1 = 1) : Channel P Q :=
  have hf' (v : V) : ‖f v‖ ≤ 1 * ‖e v‖ := (hf v).trans_eq (one_mul _).symm
  .ofContraction (f.extendOfNorm e).toLinearMap
    (fun A ↦ (LinearMap.norm_extendOfNorm_apply_le he 1 hf' A).trans_eq (one_mul _))
    (by simpa [he1, hf1] using LinearMap.extendOfNorm_eq he ⟨1, hf'⟩ 1)

/-- The extended channel agrees with `f` on the dense set. -/
lemma ofDense_apply [CompleteSpace Q.Observables] (he : DenseRange e) (hf : ∀ v, ‖f v‖ ≤ ‖e v‖)
    (he1 : e 1 = 1) (hf1 : f 1 = 1) (v : V) : ofDense he hf he1 hf1 (e v) = f v :=
  LinearMap.extendOfNorm_eq he ⟨1, fun v ↦ (hf v).trans_eq (one_mul _).symm⟩ v

end Channel
