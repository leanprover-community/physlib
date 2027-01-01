/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Physlib.ProbabilisticTheory.State.Pairing
public import Physlib.ProbabilisticTheory.State.WeakTopology
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Normal quantum states

The normal states of a quantum system are its density operators.

## i. Overview

In quantum mechanics a state is given by a density operator `ρ`, and an observable `A` has the
expectation value `tr (ρ A)`. More abstractly, a state is any assignment `ω` of expectation values
to observables. This file shows that the two agree for normal states: every normal state is
`ω A = tr (ρ A)` for exactly one density operator `ρ`.

The density operator can be read off from the state. Its matrix elements are the expectation values
`⟪y, ρ x⟫ = ω |x⟩⟨y|`.

A state is normal if the expectation values of increasing observables `Aᵢ` with supremum `A`
increase to the expectation value of `A`.

## ii. Key results

- `QuantumMechanics.DensityOperator.ofState` : the density operator of a normal state.
- `QuantumMechanics.DensityOperator.inner_ofState` : the matrix elements of the density operator.
- `QuantumMechanics.DensityOperator.equivNormalState` : the density operators are the normal states.
- `QuantumMechanics.tendsto_toUltraweak_iff` : observables converge ultraweakly when their
  expectation values converge in every density operator.
- `QuantumMechanics.isUltraweaklyContinuous_iff` : the normal states are the ultraweakly continuous
  states.

## iii. Table of contents

- A. The operator of a state
- B. Normal states on rank-one operators
- C. Normal states are density operators
- D. Normal states are ultraweakly continuous

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Theorem 19.9. [ref: hall2013quantum]

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap InnerProductSpace Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} {ω φ : (quantum H).State}

/-! ## A. The operator of a state -/

/-- The operator `ρ` of a state `ω`, defined by its matrix elements `⟪y, ρ x⟫ = ω |x⟩⟨y|`. -/
noncomputable def stateOperator (ω : (quantum H).State) : 𝓑(H) :=
  TraceClass.predualEquiv.symm (ω.extend.toContinuousLinearMap.comp TraceClass.toOperatorL)

/-- The operator of a state is positive. -/
lemma stateOperator_nonneg (ω : (quantum H).State) : 0 ≤ stateOperator ω :=
  TraceClass.predualEquiv_symm_nonneg fun x ↦
    map_nonneg ω.extend (nonneg_iff_isPositive.mpr (isPositive_rankOne_self x))

/-!
## B. Normal states on rank-one operators

Normality is `UpperScottContinuous ω`, which allows any increasing family of observables.
`ω.IsNormal` only allows sequences. On a separable Hilbert space they are the same.
-/

/-- In a normal state the expectation value of `C⋆ C` is the sum of the expectation values of the
rank-one operators `|C⋆ bᵢ⟩⟨C⋆ bᵢ|` for a Hilbert basis `bᵢ`. -/
lemma hasSum_apply_selfRankOne (hω : UpperScottContinuous ω) (b : HilbertBasis ι ℂ H) (C : 𝓑(H)) :
    HasSum (fun i ↦ ω (TraceClass.selfRankOne (star C (b i))))
      (ω ⟨star C * C, .star_mul_self C⟩) := by
  refine hasSum_of_isLUB_of_nonneg _ (fun _ ↦ map_nonneg ω (TraceClass.selfRankOne_nonneg _)) ?_
  simpa [← Set.range_comp, Function.comp_def] using hω (Set.range_nonempty _)
    (directedOn_range.mpr (Finset.sum_mono_set_of_nonneg fun _ ↦
      TraceClass.selfRankOne_nonneg _).directed_le) (TraceClass.isLUB_sum_selfRankOne b C)

/-- Normal states with the same expectation values of all rank-one operators `|x⟩⟨x|` are equal. -/
lemma ext_of_upperScottContinuous (hω : UpperScottContinuous ω) (hφ : UpperScottContinuous φ)
    (h : ∀ x : H, ω (TraceClass.selfRankOne x) = φ (TraceClass.selfRankOne x)) : ω = φ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  refine State.ext_of_effect_eq fun e ↦ ?_
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Subtype.coe_le_coe.mpr e.2.1)
  rw [show (e : (quantum H).Observables) = ⟨star C * C, .star_mul_self C⟩ from Subtype.ext hC]
  exact (hasSum_apply_selfRankOne hω b C).unique
    (by simpa only [h] using hasSum_apply_selfRankOne hφ b C)

/-- The diagonal entries of the operator of a normal state sum to one. -/
lemma hasSum_inner_stateOperator (hω : UpperScottContinuous ω) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ⟪b i, stateOperator ω (b i)⟫_ℂ) 1 := by
  have h := hasSum_apply_selfRankOne hω b 1
  simp only [star_one, one_mul] at h
  convert Complex.hasSum_ofReal.mpr h
  · simpa [stateOperator] using State.extend_apply ω (TraceClass.selfRankOne _)
  · exact ω.extend_one.symm.trans (State.extend_apply ω 1)

/-! ## C. Normal states are density operators -/

namespace DensityOperator

/-- The density operator `ρ` of a normal state `ω`. It gives the expectation values
`ω A = tr (ρ A)` and has the matrix elements `⟪y, ρ x⟫ = ω |x⟩⟨y|`. -/
noncomputable def ofState (ω : (quantum H).State) (hω : UpperScottContinuous ω) :
    DensityOperator H :=
  ofOperator (stateOperator_nonneg ω) (exists_hilbertBasis ℂ H).choose_spec.choose
    (hasSum_inner_stateOperator hω _)

/-- The matrix elements of the density operator of a normal state. -/
lemma inner_ofState (hω : UpperScottContinuous ω) (x y : H) :
    ⟪y, (ofState ω hω).1.toOperator x⟫_ℂ = ω.extend (rankOne ℂ x y) := by
  simp [ofState, ofOperator, stateOperator]

/-- A normal state is the state of its density operator. -/
@[simp]
lemma toState_ofState (hω : UpperScottContinuous ω) :
    (ofState ω hω).toState = ω := by
  refine ext_of_upperScottContinuous (upperScottContinuous_toState _) hω fun x ↦ ?_
  rw [← Complex.ofReal_inj, ← State.extend_apply, ← State.extend_apply]
  simp [TraceClass.trace_mulRight, TraceClass.trace_rankOne_smul, inner_ofState]

/-- The density operator of the state of a density operator is the density operator itself. -/
@[simp]
lemma ofState_toState (ρ : DensityOperator H) :
    ofState ρ.toState ρ.upperScottContinuous_toState = ρ :=
  toState_injective (toState_ofState _)

/-- The density operators of a quantum system are its normal states. Every normal state is the
state `A ↦ tr (ρ A)` of exactly one density operator `ρ`. -/
noncomputable def equivNormalState :
    DensityOperator H ≃ {ω : (quantum H).State // UpperScottContinuous ω} where
  toFun ρ := ⟨ρ.toState, ρ.upperScottContinuous_toState⟩
  invFun ω := ofState ω.1 ω.2
  left_inv := ofState_toState
  right_inv ω := Subtype.ext (toState_ofState ω.2)

end DensityOperator

/-! ## D. Normal states are ultraweakly continuous -/

/-- A quantum observable seen through its expectation values in all density operators. -/
noncomputable abbrev toUltraweak : (quantum H).Observables ≃ₗ[ℝ]
    State.WeakObservables (Set.range (DensityOperator.toState (H := H))) :=
  State.toWeakObservables _

/-- Observables `Aᵢ` converge ultraweakly to `B` exactly when their expectation values converge in
every density operator. -/
lemma tendsto_toUltraweak_iff {l : Filter ι} {A : ι → (quantum H).Observables}
    {B : (quantum H).Observables} :
    Tendsto (toUltraweak ∘ A) l (𝓝 (toUltraweak B)) ↔
      ∀ ρ : DensityOperator H, Tendsto (fun i ↦ ρ.toState (A i)) l (𝓝 (ρ.toState B)) :=
  State.tendsto_weakObservables_iff.trans Set.forall_mem_range

/-- A state is ultraweakly continuous when its expectation values converge for all ultraweakly
convergent observables. -/
def IsUltraweaklyContinuous (ω : (quantum H).State) : Prop :=
  ω.ContinuousIn (Set.range DensityOperator.toState)

/-- The normal states of a quantum system are the ultraweakly continuous states. -/
lemma isUltraweaklyContinuous_iff : IsUltraweaklyContinuous ω ↔ UpperScottContinuous ω := by
  have h : Set.range DensityOperator.toState = {φ : (quantum H).State | UpperScottContinuous φ} :=
    Set.ext fun φ ↦ ⟨by rintro ⟨ρ, rfl⟩; exact ρ.upperScottContinuous_toState,
      fun hφ ↦ ⟨_, DensityOperator.toState_ofState hφ⟩⟩
  rw [IsUltraweaklyContinuous, h, State.continuousIn_iff_upperScottContinuous]

end QuantumMechanics
