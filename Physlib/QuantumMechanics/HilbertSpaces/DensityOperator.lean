/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Supremum
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.HilbertSpaces.Basic

/-!
# Density operators

The positive trace-class operators of trace one on the Hilbert space of a quantum system.

## i. Overview

A density operator of a quantum system is a positive trace-class operator of trace one on its
Hilbert space. The Hilbert space can have any dimension.

The state of a density operator `ρ` assigns the value `tr (ρ A)` to a bounded operator `A`.
Different density operators give different states.

The state of a density operator is normal. If observables `Aᵢ` increase to an observable `A`, the
expectation values `tr (ρ Aᵢ)` increase to `tr (ρ A)`.

## ii. Key results

- `QuantumMechanics.DensityOperator` : the density operators.
- `QuantumMechanics.DensityOperator.ofOperator` : a positive operator whose diagonal entries sum to
  one is a density operator.
- `QuantumMechanics.DensityOperator.isClosed` : the density operators are closed in the trace
  class, so they are complete.
- `QuantumMechanics.DensityOperator.toState` : the state of a density operator.
- `QuantumMechanics.DensityOperator.toState_injective` : different density operators give
  different states.
- `QuantumMechanics.DensityOperator.upperScottContinuous_toState` : expectation values in the state
  of a density operator preserve suprema of increasing families of observables.
- `QuantumMechanics.DensityOperator.isNormal_toState` : the state of a density operator is normal
  for increasing sequences of observables.

## iii. Table of contents

- A. Density operators
- B. The state of a density operator
- C. States of density operators are normal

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

/-- The density operators are a closed subset of the trace class. -/
lemma isClosed : IsClosed {ρ : TraceClass H | 0 ≤ ρ.toOperator ∧ ρ.trace = 1} :=
  (isClosed_Ici.preimage TraceClass.toOperatorL.continuous).inter
    (isClosed_singleton.preimage TraceClass.continuous_trace)

/-- The density operators are complete in the trace norm. -/
instance : CompleteSpace (DensityOperator H) := isClosed.completeSpace_coe

/-- A positive operator is a density operator if its diagonal entries in a Hilbert basis sum to
one. -/
def ofOperator {ρ : 𝓑(H)} (hρ : 0 ≤ ρ) (b : HilbertBasis ι ℂ H)
    (h : HasSum (fun i ↦ ⟪b i, ρ (b i)⟫_ℂ) 1) : DensityOperator H :=
  ⟨.ofOperator ρ ((IsTraceClass.iff_summable_of_nonneg hρ b).mpr h.summable), hρ,
    (TraceClass.hasSum_trace _ b).unique h⟩

/-- A density operator has trace norm one. -/
@[simp] lemma norm_eq_one (ρ : DensityOperator H) : ‖ρ.1‖ = 1 := by
  rw [TraceClass.norm_eq_trace_of_nonneg ρ.2.1, ρ.2.2, Complex.one_re]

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

/-! ## C. States of density operators are normal -/

/-- If observables `Aᵢ` increase to an observable `A`, the expectation values `tr (ρ Aᵢ)` in the
state of the density operator `ρ` increase to `tr (ρ A)`. -/
lemma upperScottContinuous_toState (ρ : DensityOperator H) : UpperScottContinuous ρ.toState := by
  intro d hd hdir B hB
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  have hρ (A : (quantum H).Observables) : ((A : 𝓑(H)) • ρ.1).trace.re = ρ.toState A := by
    rw [toState_apply, TraceClass.trace_mulRight]
  have h := TraceClass.tendsto_trace_smul_of_isLUB (A := (Subtype.val : d → selfAdjoint 𝓑(H)))
    (B := B) (Subtype.val_monotone _) (Subtype.range_coe.symm ▸ hB) ρ.1
  rw [Set.image_eq_range, ← hρ]
  exact isLUB_of_tendsto_atTop ((OrderHomClass.mono ρ.toState).comp (Subtype.val_monotone _))
    (((Complex.continuous_re.tendsto _).comp h).congr fun A ↦ hρ A.1)

/-- The state of a density operator is normal for increasing sequences of observables. -/
lemma isNormal_toState (ρ : DensityOperator H) : ρ.toState.IsNormal :=
  Channel.isNormal_of_upperScottContinuous ρ.upperScottContinuous_toState

end DensityOperator

end QuantumMechanics
