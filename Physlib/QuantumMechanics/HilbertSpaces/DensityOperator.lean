/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.AbsoluteValue
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Functional
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.HilbertSpaces.Basic

/-!
# Density operators

The positive trace-class operators of trace one on the Hilbert space of a quantum system.

## i. Overview

A density operator of a quantum system is a positive trace-class operator of trace one on its
Hilbert space. The Hilbert space can have any dimension.

The state of a density operator `ρ` assigns the value `tr (A ρ)` to a bounded operator `A`.
Different density operators give different states.

## ii. Key results

- `QuantumMechanics.DensityOperator` : the density operators.
- `QuantumMechanics.DensityOperator.ofHasSum` : a positive operator whose diagonal entries sum to
  one is a density operator.
- `QuantumMechanics.DensityOperator.toState` : the state of a density operator.
- `QuantumMechanics.DensityOperator.toState_injective` : different density operators give
  different states.

## iii. Table of contents

- A. Density operators
- B. The state of a density operator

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
def ofHasSum {ρ : 𝓑(H)} (hρ : 0 ≤ ρ) (b : HilbertBasis ι ℂ H)
    (h : HasSum (fun i ↦ ⟪b i, ρ (b i)⟫_ℂ) 1) : DensityOperator H :=
  ⟨.ofOperator ρ ((IsTraceClass.iff_summable_of_nonneg hρ b).mpr h.summable), hρ,
    (TraceClass.hasSum_trace _ b).unique h⟩

/-! ## B. The state of a density operator -/

/-- The state of a density operator `ρ` assigns the value `tr (A ρ)` to the operator `A`. -/
noncomputable def toState (ρ : DensityOperator H) : (quantum H).State :=
  (State.complexEquiv 𝓑(H)).symm
    ⟨.mk₀ (TraceClass.traceFunctional ρ.1)
      fun _ hA ↦ TraceClass.trace_smul_nonneg hA ρ.2.1,
    (congrArg TraceClass.trace (one_smul 𝓑(H) ρ.1)).trans ρ.2.2⟩

/-- The state of `ρ` sends `A` to `tr (A ρ)`. -/
@[simp]
lemma extend_toState (ρ : DensityOperator H) (A : 𝓑(H)) :
    ρ.toState.extend A = (A • ρ.1).trace :=
  DFunLike.congr_fun (congrArg Subtype.val ((State.complexEquiv 𝓑(H)).apply_symm_apply _)) A

/-- The value of an observable in the state of `ρ` is `tr (A ρ)`. -/
lemma toState_apply (ρ : DensityOperator H) (A : (quantum H).Observables) :
    (ρ.toState A : ℂ) = ((A : 𝓑(H)) • ρ.1).trace := by
  rw [← State.extend_apply, extend_toState]

/-- Different density operators give different states. -/
lemma toState_injective : Function.Injective (toState (H := H)) := by
  intro ρ σ h
  refine Subtype.ext (TraceClass.traceFunctional_injective (LinearMap.ext fun A ↦ ?_))
  rw [TraceClass.traceFunctional_apply, TraceClass.traceFunctional_apply, ← extend_toState,
    ← extend_toState, h]

end DensityOperator

end QuantumMechanics
