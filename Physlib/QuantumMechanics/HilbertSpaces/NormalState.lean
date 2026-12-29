/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Physlib.ProbabilisticTheory.State.Pairing
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Normal quantum states

The normal states of a quantum system are its density operators.

## i. Overview

A state of a quantum system gives every observable an expectation value. A unit vector `v` gives the
values `⟪v, A v⟫`, but not every state comes from a vector. A thermal state is a mixture of energy
levels. One half of an entangled pair has no state vector of its own.

A density operator `ρ` describes all of these by `ω A = tr (ρ A)`. Every normal state `ω` has
exactly one such `ρ`. Its matrix elements are `⟪y, ρ x⟫ = ω |x⟩⟨y|`.

## ii. Key results

- `QuantumMechanics.densityOperator` : the density operator of a normal state.
- `QuantumMechanics.inner_densityOperator` : the matrix elements of the density operator.
- `QuantumMechanics.densityOperatorEquiv` : the normal states are the density operators.
- `QuantumMechanics.upperScottContinuous_iff_isNormal` : on a separable Hilbert space normality can be
  tested on increasing sequences of observables.

## iii. Table of contents

- A. The density operator of a normal state
- B. Normal states are density operators
- C. Normality on a separable Hilbert space

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 19.9. [ref: hall2013quantum]

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} {ω φ : (quantum H).State}

/-! ## A. The density operator of a normal state -/

/-- The operator of a state `ω` has the matrix elements `⟪y, B x⟫ = ω |x⟩⟨y|`. -/
noncomputable def stateOperator (ω : (quantum H).State) : 𝓑(H) :=
  TraceClass.predualEquiv.symm (ω.extend.toContinuousLinearMap.comp TraceClass.toOperatorL)

/-- The matrix elements of the operator of a state `ω` are the values `ω |x⟩⟨y|`. -/
lemma inner_stateOperator (ω : (quantum H).State) (x y : H) :
    ⟪y, stateOperator ω x⟫_ℂ = ω.extend (rankOne ℂ x y) := by
  simp [stateOperator]

/-- The operator of a state is positive. -/
lemma stateOperator_nonneg (ω : (quantum H).State) : 0 ≤ stateOperator ω := by
  refine TraceClass.nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_
  intro x
  rw [TraceClass.trace_smul_rankOne, inner_stateOperator]
  exact map_nonneg ω.extend (nonneg_iff_isPositive.mpr (isPositive_rankOne_self x))

/-- The diagonal entries of the operator of a normal state sum to one. -/
lemma hasSum_inner_stateOperator (hω : UpperScottContinuous ω) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ⟪b i, stateOperator ω (b i)⟫_ℂ) 1 := by
  have hr (i : ι) : (0 : (quantum H).Observables) ≤
      ⟨rankOne ℂ (b i) (b i), (isPositive_rankOne_self _).isSelfAdjoint⟩ :=
    nonneg_iff_isPositive.mpr (isPositive_rankOne_self _)
  have h := hω (Set.range_nonempty _) (directedOn_range.mpr
    (Finset.sum_mono_set_of_nonneg hr).directed_le)
    (by simpa using TraceClass.isLUB_sum_rankOne b 1)
  have hs := hasSum_of_isLUB_of_nonneg _ (fun i ↦ map_nonneg ω (hr i))
    (by simpa [← Set.range_comp, Function.comp_def] using h)
  convert Complex.hasSum_ofReal.mpr hs
  · exact (inner_stateOperator ω _ _).trans (State.extend_apply ω ⟨_, _⟩)
  · exact ω.extend_one.symm.trans (State.extend_apply ω 1)

/-- The density operator `ρ` of a normal state `ω` has the matrix elements
`⟪y, ρ x⟫ = ω |x⟩⟨y|`. -/
noncomputable def densityOperator (ω : (quantum H).State) (hω : UpperScottContinuous ω) :
    DensityOperator H :=
  ⟨.ofOperator (stateOperator ω) (by
      obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
      exact (IsTraceClass.iff_summable_of_nonneg (stateOperator_nonneg ω) b).mpr
        (hasSum_inner_stateOperator hω b).summable),
    stateOperator_nonneg ω, by
      obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
      exact (TraceClass.hasSum_trace _ b).unique (hasSum_inner_stateOperator hω b)⟩

/-- The matrix elements of the density operator of a normal state `ω` are the values
`ω |x⟩⟨y|`. -/
lemma inner_densityOperator (hω : UpperScottContinuous ω) (x y : H) :
    ⟪y, (densityOperator ω hω).1.toOperator x⟫_ℂ = ω.extend (rankOne ℂ x y) :=
  inner_stateOperator ω x y

/-! ## B. Normal states are density operators -/

/-- Normal states with the same expectation values of all trace-class observables are equal. -/
lemma ext_of_upperScottContinuous (hω : UpperScottContinuous ω) (hφ : UpperScottContinuous φ)
    (h : ∀ A : (quantum H).Observables, (A : 𝓑(H)).IsTraceClass → ω A = φ A) : ω = φ := by
  refine State.ext_of_effect_eq ?_
  intro e
  obtain ⟨d, hd, hdir, ht, he⟩ := TraceClass.exists_directedOn_isLUB e.2.1
  refine (hω hd hdir he).unique ?_
  rw [Set.image_congr fun A hA ↦ h A (ht A hA)]
  exact hφ hd hdir he

/-- A normal state is the state of its density operator. -/
@[simp]
lemma toState_densityOperator (hω : UpperScottContinuous ω) :
    (densityOperator ω hω).toState = ω := by
  refine ext_of_upperScottContinuous (DensityOperator.upperScottContinuous_toState _) hω ?_
  intro A hA
  rw [← Complex.ofReal_inj, ← State.extend_apply, ← State.extend_apply,
    DensityOperator.extend_toState]
  exact TraceClass.trace_predualEquiv_symm_smul _ (.ofOperator A.1 hA)

/-- The density operator of the state of a density operator is the density operator itself. -/
@[simp]
lemma densityOperator_toState (ρ : DensityOperator H) :
    densityOperator ρ.toState ρ.upperScottContinuous_toState = ρ :=
  DensityOperator.toState_injective (toState_densityOperator _)

/-- The normal states of a quantum system are its density operators. Every normal state is the
state `A ↦ tr (ρ A)` of exactly one density operator `ρ`. -/
noncomputable def densityOperatorEquiv :
    {ω : (quantum H).State // UpperScottContinuous ω} ≃ DensityOperator H where
  toFun ω := densityOperator ω.1 ω.2
  invFun ρ := ⟨ρ.toState, ρ.upperScottContinuous_toState⟩
  left_inv ω := Subtype.ext (toState_densityOperator ω.2)
  right_inv := densityOperator_toState

/-! ## C. Normality on a separable Hilbert space -/

/-- On a separable Hilbert space a channel, such as a state, preserves suprema of all increasing
families of observables exactly when it is normal. -/
lemma upperScottContinuous_iff_isNormal [TopologicalSpace.SeparableSpace H]
    {P : ProbabilisticTheory} {Φ : Channel (quantum H) P} :
    UpperScottContinuous Φ ↔ Φ.IsNormal := by
  refine ⟨Channel.isNormal_of_upperScottContinuous, ?_⟩
  intro hΦ d hd hdir A hA
  obtain ⟨u, hu, hud, huA⟩ := TraceClass.exists_monotone_isLUB hd hdir hA
  refine ⟨(OrderHomClass.mono Φ).mem_upperBounds_image hA.1, ?_⟩
  intro B hB
  refine (hΦ u A hu huA).2 (Set.forall_mem_range.mpr ?_)
  intro n
  exact hB (Set.mem_image_of_mem Φ (hud n))

end QuantumMechanics
