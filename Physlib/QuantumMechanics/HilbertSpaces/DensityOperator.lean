/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.AbsoluteValue
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Duality
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.HilbertSpaces.Basic

/-!
# Density operators

The positive trace-class operators of trace one on the Hilbert space of a quantum system.

## i. Overview

A density operator of a quantum system is a positive trace-class operator of trace one on its
Hilbert space. The Hilbert space can have any dimension. Its trace norm is one. A sequence of
density operators that is Cauchy in the trace norm converges to a density operator.

The state of a density operator `ρ` assigns the value `tr (ρ A)` to a bounded operator `A`.
Different density operators give different states.

Every bounded functional on the trace class is `T ↦ tr (A T)` for a unique bounded operator `A`.
The bounded operators of a quantum system are therefore a W⋆-algebra.

## ii. Key results

- `QuantumMechanics.DensityOperator` : the density operators.
- `QuantumMechanics.DensityOperator.ofOperator` : a positive operator whose diagonal entries sum to
  one is a density operator.
- `QuantumMechanics.DensityOperator.norm_eq_one` : a density operator has trace norm one.
- `QuantumMechanics.DensityOperator.isClosed` : the density operators are closed in the trace
  class, so they are complete.
- `QuantumMechanics.DensityOperator.toState` : the state of a density operator.
- `QuantumMechanics.DensityOperator.toState_injective` : different density operators give
  different states.
- `QuantumMechanics.instWStarAlgebra` : the bounded operators are a W⋆-algebra with the trace class
  as predual.

## iii. Table of contents

- A. Density operators
- B. The state of a density operator
- C. The bounded operators as a W⋆-algebra

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ## A. Density operators -/

variable (H) in
/-- A density operator is a positive trace-class operator of trace one. -/
abbrev DensityOperator := {ρ : TraceClass H // 0 ≤ ρ.toOperator ∧ ρ.trace = 1}

namespace DensityOperator

/-- A positive operator is a density operator if its diagonal entries in a Hilbert basis sum to
one. -/
def ofOperator {ρ : 𝓑(H)} (hρ : 0 ≤ ρ) (b : HilbertBasis ι ℂ H)
    (h : HasSum (fun i ↦ ⟪b i, ρ (b i)⟫_ℂ) 1) : DensityOperator H :=
  ⟨.ofOperator ρ ((isTraceClass_iff_summable_of_nonneg hρ b).mpr h.summable), hρ,
    (TraceClass.hasSum_trace _ b).unique h⟩

/-- A density operator has trace norm one. -/
@[simp] lemma norm_eq_one (ρ : DensityOperator H) : ‖ρ.1‖ = 1 := by
  rw [TraceClass.norm_eq_trace_of_nonneg ρ.2.1, ρ.2.2, Complex.one_re]

/-- The density operators are a closed subset of the trace class. -/
lemma isClosed : IsClosed {ρ : TraceClass H | 0 ≤ ρ.toOperator ∧ ρ.trace = 1} :=
  (isClosed_le (f := fun _ : TraceClass H ↦ (0 : 𝓑(H))) continuous_const
    TraceClass.toOperatorL.continuous).inter
    (isClosed_eq TraceClass.continuous_trace continuous_const)

/-- The density operators are complete in the trace norm. -/
instance : CompleteSpace (DensityOperator H) := isClosed.completeSpace_coe

/-! ## B. The state of a density operator -/

/-- The state of a density operator `ρ` assigns the value `tr (ρ A)` to the operator `A`. -/
noncomputable def toState (ρ : DensityOperator H) : (quantum H).State :=
  (State.complexEquiv 𝓑(H)).symm
    ⟨.mk₀ (TraceClass.traceFunctional ρ.1)
      fun _ hA ↦ TraceClass.trace_smul_nonneg hA ρ.2.1,
    (congrArg TraceClass.trace (one_smul 𝓑(H) ρ.1)).trans ρ.2.2⟩

/-- The state of `ρ` sends `A` to `tr (ρ A)`. -/
@[simp]
lemma extend_toState (ρ : DensityOperator H) (A : 𝓑(H)) :
    ρ.toState.extend A = (ρ.val.mulRight A).trace := by
  rw [TraceClass.trace_mulRight]
  exact DFunLike.congr_fun
    (congrArg Subtype.val ((State.complexEquiv 𝓑(H)).apply_symm_apply _)) A

/-- The expectation of `A` in the state of `ρ` is the real part of `tr (ρ A)`. -/
lemma toState_apply (ρ : DensityOperator H) (A : (quantum H).Observables) :
    ρ.toState A = (ρ.val.mulRight A).trace.re := by
  simpa only [State.extend_apply, Complex.ofReal_re] using
    congrArg Complex.re (extend_toState ρ A)

/-- Different density operators give different states. -/
lemma toState_injective : Function.Injective (toState (H := H)) := by
  intro ρ σ h
  refine Subtype.ext (TraceClass.traceFunctional_injective ?_)
  ext A
  simpa only [extend_toState, TraceClass.trace_mulRight, TraceClass.traceFunctional_apply] using
    congrArg (fun ω : (quantum H).State ↦ ω.extend A) h

end DensityOperator

/-! ## C. The bounded operators as a W⋆-algebra -/

/-- The bounded operators are a W⋆-algebra with the trace class as predual. -/
instance instWStarAlgebra : WStarAlgebra 𝓑(H) where
  exists_predual := ⟨TraceClass H, inferInstance, inferInstance, inferInstance,
    ⟨TraceClass.predualEquiv.symm.trans adjoint⟩⟩

end QuantumMechanics
