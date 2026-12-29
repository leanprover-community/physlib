/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.NormalState

/-!
# Normal channels of quantum systems

A normal channel evolves density operators.

## i. Overview

A channel `Φ` evolves an observable `A` to `Φ(A)` in the Heisenberg picture. If `Φ` is normal, it
evolves a density operator `ρ` to a density operator `Φ⋆ ρ` in the Schrödinger picture. Both give
the expectation value `tr (Φ⋆ρ A) = tr (ρ Φ(A))`.

A channel is normal when it preserves suprema of increasing sequences of observables. On a separable
Hilbert space it then preserves suprema of all increasing families of observables.

## ii. Key results

- `QuantumMechanics.DensityOperator.comap` : the density operator `Φ⋆ ρ`.
- `QuantumMechanics.DensityOperator.trace_comap` : the expectation values
  `tr (Φ⋆ρ A) = tr (ρ Φ(A))`.
- `QuantumMechanics.upperScottContinuous_iff_isNormal` : on a separable Hilbert space the normal
  channels are the channels that preserve suprema of all increasing families.

## iii. Table of contents

- A. Normality on a separable Hilbert space
- B. The evolution of density operators

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QuantumMechanics

variable? {H K : Type*} [QuantumHilbertSpace H] [QuantumHilbertSpace K] =>
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## A. Normality on a separable Hilbert space -/

/-- On a separable Hilbert space a channel, such as a state, preserves suprema of all increasing
families of observables exactly when it is normal. -/
lemma upperScottContinuous_iff_isNormal [TopologicalSpace.SeparableSpace H]
    {P : ProbabilisticTheory} {Φ : Channel (quantum H) P} :
    UpperScottContinuous Φ ↔ Φ.IsNormal := by
  refine ⟨Channel.isNormal_of_upperScottContinuous, fun hΦ d hd hdir A hA ↦ ?_⟩
  obtain ⟨u, hu, hud, huA⟩ := TraceClass.exists_monotone_isLUB hd hdir hA
  exact ⟨(OrderHomClass.mono Φ).mem_upperBounds_image hA.1, fun B hB ↦
    (hΦ u A hu huA).2 (Set.forall_mem_range.mpr fun n ↦ hB (Set.mem_image_of_mem Φ (hud n)))⟩

/-! ## B. The evolution of density operators -/

namespace DensityOperator

variable (ρ : DensityOperator K) {Φ : Channel (quantum H) (quantum K)}
  (hΦ : UpperScottContinuous Φ)

/-- A normal channel `Φ` evolves the density operator `ρ` to the density operator `Φ⋆ ρ`. -/
noncomputable def comap : DensityOperator H :=
  densityOperator (ρ.toState.comap Φ) (hΦ.comp ρ.upperScottContinuous_toState)

/-- The state of `Φ⋆ ρ` is the state `ω ∘ Φ` for the state `ω` of `ρ`. -/
@[simp]
lemma toState_comap : (ρ.comap hΦ).toState = ρ.toState.comap Φ :=
  toState_densityOperator _

/-- The expectation value of `A` after the evolution is `tr (Φ⋆ρ A) = tr (ρ Φ(A))`. -/
lemma trace_comap (A : 𝓑(H)) :
    ((ρ.comap hΦ).1.mulRight A).trace = (ρ.1.mulRight (Φ.extend A)).trace := by
  rw [← extend_toState, toState_comap, State.extend_comap, ← extend_toState]
  rfl

/-- The matrix elements of `Φ⋆ ρ` are `⟪y, Φ⋆ρ x⟫ = tr (ρ Φ(|x⟩⟨y|))`. -/
lemma inner_comap (x y : H) : ⟪y, (ρ.comap hΦ).1.toOperator x⟫_ℂ =
    (ρ.1.mulRight (Φ.extend (InnerProductSpace.rankOne ℂ x y))).trace := by
  rw [← trace_comap, TraceClass.trace_mulRight, TraceClass.trace_rankOne_smul]

end DensityOperator

end QuantumMechanics
