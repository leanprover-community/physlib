/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Basic

/-!
# The ideal of trace-class operators

The trace-class operators are a left ideal of the bounded operators.

## i. Overview

Sums of trace-class operators and their products with bounded operators are trace class. The
trace-class operators are therefore a left ideal and a bounded operator `A` acts on a trace-class
operator `T` by `A • T`. The adjoint of a trace-class operator is trace class too. The
trace-class operators have their own type, since their natural norm is not the operator norm.

## ii. Key results

- `ContinuousLinearMap.traceClassIdeal` : the left ideal of trace-class operators.
- `ContinuousLinearMap.TraceClass` : the space of trace-class operators.
- `ContinuousLinearMap.TraceClass.toOperator` : the inclusion into the bounded operators.

## iii. Table of contents

- A. The left ideal
- B. The space of trace-class operators
- C. Adjoints and right multiplication

## iv. References

* None.

-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. The left ideal -/

variable (H) in
/-- The trace-class operators as a left ideal of the bounded operators. -/
def traceClassIdeal : Submodule (H →L[ℂ] H) (H →L[ℂ] H) where
  carrier := {T | T.IsTraceClass}
  zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  add_mem' := IsTraceClass.add
  smul_mem' A _ := fun ⟨_, _, hT⟩ ↦ ⟨_, _, hT.mul_left A⟩

/-! ## B. The space of trace-class operators -/

variable (H) in
/-- The space of trace-class operators. It does not carry the operator norm. -/
def TraceClass : Type _ := traceClassIdeal H

namespace TraceClass

instance : AddCommGroup (TraceClass H) := inferInstanceAs (AddCommGroup (traceClassIdeal H))

instance : Module (H →L[ℂ] H) (TraceClass H) :=
  inferInstanceAs (Module (H →L[ℂ] H) (traceClassIdeal H))

instance : Module ℂ (TraceClass H) := inferInstanceAs (Module ℂ (traceClassIdeal H))

instance : IsScalarTower ℂ (H →L[ℂ] H) (TraceClass H) :=
  inferInstanceAs (IsScalarTower ℂ (H →L[ℂ] H) (traceClassIdeal H))

/-- The inclusion of the trace class into the bounded operators. -/
def toOperator : TraceClass H →ₗ[H →L[ℂ] H] H →L[ℂ] H := (traceClassIdeal H).subtype

lemma toOperator_injective : Function.Injective (toOperator (H := H)) := Subtype.val_injective

lemma isTraceClass (T : TraceClass H) : (toOperator T).IsTraceClass := T.2

/-- A trace-class bounded operator as an element of the trace class. -/
def ofOperator (T : H →L[ℂ] H) (hT : T.IsTraceClass) : TraceClass H :=
  (⟨T, hT⟩ : traceClassIdeal H)

@[simp] lemma toOperator_ofOperator (T : H →L[ℂ] H) (hT : T.IsTraceClass) :
    toOperator (ofOperator T hT) = T := rfl

/-! ## C. Adjoints and right multiplication -/

variable [CompleteSpace H]

noncomputable instance : StarAddMonoid (TraceClass H) where
  star T := ofOperator (star (toOperator T)) T.isTraceClass.star
  star_involutive _ := toOperator_injective (star_star _)
  star_add _ _ := toOperator_injective (star_add _ _)

@[simp] lemma toOperator_star (T : TraceClass H) : toOperator (star T) = star (toOperator T) := rfl

instance : StarModule ℂ (TraceClass H) where
  star_smul _ _ := toOperator_injective (star_smul _ _)

/-- Multiplication by a bounded operator on the right. -/
def mulRight (A : H →L[ℂ] H) (T : TraceClass H) : TraceClass H :=
  ofOperator (toOperator T * A) <| by
    obtain ⟨_, _, h⟩ := T.isTraceClass
    exact ⟨_, _, h.mul_right A⟩

@[simp] lemma toOperator_mulRight (A : H →L[ℂ] H) (T : TraceClass H) :
    toOperator (mulRight A T) = toOperator T * A := rfl

lemma mulRight_mulRight (A B : H →L[ℂ] H) (T : TraceClass H) :
    mulRight A (mulRight B T) = mulRight (B * A) T :=
  toOperator_injective (mul_assoc _ _ _)

end TraceClass

end ContinuousLinearMap
