/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
public import Physlib.QuantumMechanics.HilbertSpaces.Effect
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState

/-!
# Normal quantum states

The normal states of a quantum system are its density operators.

## i. Overview

A density operator `ρ` gives the state in which an observable `A` has the expectation value
`tr (ρ A)`. The probability of finding the system in the pure state of a unit vector `v` is
`⟪v, ρ v⟫`. Every normal state of a quantum system arises this way from a unique density operator.

## ii. Key results

- `QuantumMechanics.ext_of_upperScottContinuous` : a normal state is determined by the probabilities
  of the pure states.
- `QuantumMechanics.densityOperator` : the density operator of a normal state.
- `QuantumMechanics.densityOperatorEquiv` : the normal states are the density operators.

## iii. Table of contents

- A. The probabilities of the pure states
- B. The density operator of a normal state
- C. Normal states are density operators

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap InnerProductSpace Projectivization
open scoped ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} {ω φ : (quantum H).State}

/-! ## A. The probabilities of the pure states -/

/-- In a state `ω` the pure state of `v` has the probability `ω |v⟩⟨v| / ‖v‖²`. -/
lemma apply_toEffect_mk (ω : (quantum H).State) (v : H) (hv : v ≠ 0) :
    (ω (mk ℂ v hv).submodule.toEffect : ℂ) = ω.extend (rankOne ℂ v v) / ‖v‖ ^ 2 := by
  have h : (‖v‖ ^ 2 : ℂ) • ((mk ℂ v hv).submodule.toEffect : 𝓑(H)) = rankOne ℂ v v := by
    ext x
    simpa [submodule_mk] using Submodule.smul_starProjection_singleton ℂ (v := v) x
  rw [← h, map_smul, smul_eq_mul, State.extend_apply, mul_div_cancel_left₀ _ (by simpa using hv)]

/-- In the state of a density operator `ρ` the pure state of `v` has the probability
`⟪v, ρ v⟫ / ‖v‖²`. -/
lemma toState_toEffect_mk (ρ : DensityOperator H) (v : H) (hv : v ≠ 0) :
    (ρ.toState (mk ℂ v hv).submodule.toEffect : ℂ) = ⟪v, ρ.1.toOperator v⟫_ℂ / ‖v‖ ^ 2 := by
  rw [apply_toEffect_mk, DensityOperator.extend_toState, TraceClass.trace_mulRight,
    TraceClass.trace_rankOne_smul]

/-- In a normal state the expectation value of `C⋆ C` is the sum of the expectation values of the
rank-one operators `|C⋆ bᵢ⟩⟨C⋆ bᵢ|` for a Hilbert basis `bᵢ`. -/
lemma hasSum_extend_rankOne (hω : UpperScottContinuous ω) (b : HilbertBasis ι ℂ H) (C : 𝓑(H)) :
    HasSum (fun i ↦ ω.extend (rankOne ℂ (star C (b i)) (star C (b i))))
      (ω.extend (star C * C)) := by
  have hr (i : ι) : (0 : (quantum H).Observables) ≤ ⟨rankOne ℂ (star C (b i)) (star C (b i)),
      (isPositive_rankOne_self _).isSelfAdjoint⟩ :=
    nonneg_iff_isPositive.mpr (isPositive_rankOne_self _)
  have h := hω (Set.range_nonempty _) (directedOn_range.mpr
    (Finset.sum_mono_set_of_nonneg hr).directed_le) (TraceClass.isLUB_sum_rankOne b C)
  have hs := hasSum_of_isLUB_of_nonneg _ (fun i ↦ map_nonneg ω (hr i))
    (by simpa [← Set.range_comp, Function.comp_def] using h)
  convert Complex.hasSum_ofReal.mpr hs <;> exact State.extend_apply ω ⟨_, _⟩

/-- Normal states that give all pure states the same probabilities are equal. -/
lemma ext_of_upperScottContinuous (hω : UpperScottContinuous ω) (hφ : UpperScottContinuous φ)
    (h : ∀ p : ℙ ℂ H, ω p.submodule.toEffect = φ p.submodule.toEffect) : ω = φ := by
  have hr (x : H) : ω.extend (rankOne ℂ x x) = φ.extend (rankOne ℂ x x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := congrArg Complex.ofReal (h (mk ℂ x hx))
      rwa [apply_toEffect_mk, apply_toEffect_mk, div_left_inj₀ (by simpa using hx)] at this
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  have hp {A : 𝓑(H)} (hA : 0 ≤ A) : ω.extend A = φ.extend A := by
    obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
    exact (hasSum_extend_rankOne hω b C).unique (by simpa [hr] using hasSum_extend_rankOne hφ b C)
  ext A
  rw [← Complex.ofReal_inj, ← State.extend_apply, ← State.extend_apply,
    ← CFC.posPart_sub_negPart (A : 𝓑(H)) A.2, map_sub, map_sub, hp (CFC.posPart_nonneg _),
    hp (CFC.negPart_nonneg _)]

/-! ## B. The density operator of a normal state -/

/-- Every state `ω` has a positive operator `B` with the matrix elements `⟪y, B x⟫ = ω |x⟩⟨y|`. -/
lemma exists_inner_eq_extend_rankOne (ω : (quantum H).State) :
    ∃ B : 𝓑(H), 0 ≤ B ∧ ∀ x y, ⟪y, B x⟫_ℂ = ω.extend (rankOne ℂ x y) := by
  obtain ⟨B, hB⟩ := TraceClass.tracePairing_surjective
    (ω.extend.toContinuousLinearMap.comp TraceClass.toOperatorL)
  have hω (x y : H) : ⟪y, B x⟫_ℂ = ω.extend (rankOne ℂ x y) := by
    simpa using DFunLike.congr_fun hB (TraceClass.rankOne x y)
  refine ⟨B, TraceClass.nonneg_iff_trace_smul_rankOne_nonneg.mpr ?_, hω⟩
  intro x
  simpa [hω] using map_nonneg ω.extend (nonneg_iff_isPositive.mpr (isPositive_rankOne_self x))

/-- A normal state is the state of a density operator. -/
lemma exists_toState_eq (hω : UpperScottContinuous ω) :
    ∃ ρ : DensityOperator H, ρ.toState = ω := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  obtain ⟨B, hB, hBω⟩ := exists_inner_eq_extend_rankOne ω
  refine ⟨.ofOperator hB b (by simpa [hBω] using hasSum_extend_rankOne hω b 1),
    ext_of_upperScottContinuous (DensityOperator.upperScottContinuous_toState _) hω ?_⟩
  intro p
  induction p using Projectivization.ind with | h v hv => ?_
  rw [← Complex.ofReal_inj, toState_toEffect_mk, apply_toEffect_mk, ← hBω]
  rfl

/-- The density operator `ρ` of a normal state `ω`, for which `ω A = tr (ρ A)`. -/
noncomputable def densityOperator (ω : (quantum H).State) (hω : UpperScottContinuous ω) :
    DensityOperator H :=
  (exists_toState_eq hω).choose

/-! ## C. Normal states are density operators -/

/-- A normal state is the state of its density operator. -/
@[simp]
lemma toState_densityOperator (hω : UpperScottContinuous ω) :
    (densityOperator ω hω).toState = ω :=
  (exists_toState_eq hω).choose_spec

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

end QuantumMechanics
