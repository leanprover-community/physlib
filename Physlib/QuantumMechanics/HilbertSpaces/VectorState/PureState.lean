/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.Effect
public import Physlib.QuantumMechanics.HilbertSpaces.NormalState
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState.Basic

/-!
# Vector states are the pure normal states

The pure normal states of a quantum system are the rays of its Hilbert space.

## i. Overview

Each element of the projective Hilbert space defines a vector state. For the ray through a unit
vector `v` it is given by `A ↦ ⟪v, A v⟫`. The vector states are exactly the pure normal states of
the quantum system.

## ii. Key results

- `QuantumMechanics.isPure_vectorState` : vector states are pure.
- `QuantumMechanics.upperScottContinuous_vectorState` : vector states are normal.
- `QuantumMechanics.exists_eq_vectorState_of_isPure` : every pure normal state is a vector state.
- `QuantumMechanics.rayEquiv` : the pure normal states are the rays of the Hilbert space.

## iii. Table of contents

- A. Vector states are pure
- B. Vector states are normal
- C. The pure normal states are the vector states

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap InnerProductSpace Projectivization
open scoped ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Vector states are pure -/

/-- Vector states are pure. -/
lemma isPure_vectorState (p : ℙ ℂ H) : (vectorState p).IsPure := by
  refine Channel.isExtreme_iff_forall_mix_eq.mpr fun φ ψ t ht0 ht1 h ↦ ?_
  have hp := vectorState_apply_toEffect p
  rw [← apply_toEffect_eq_one_iff, ← hp, ← h]
  exact Channel.apply_eq_of_mix ht0 ht1
    (by rw [h, show (vectorState p).mapEffect _ = 1 from Subtype.ext hp]; exact Effect.isSharp_one)

/-! ## B. Vector states are normal -/

/-- Vector states are normal. -/
lemma upperScottContinuous_vectorState (p : ℙ ℂ H) : UpperScottContinuous (vectorState p) :=
  (DensityOperator.ofRay p).upperScottContinuous_toState

/-! ## C. The pure normal states are the vector states -/

/-- Every pure normal state is the vector state of a ray. -/
lemma exists_eq_vectorState_of_isPure {ω : (quantum H).State} (hn : UpperScottContinuous ω)
    (hp : ω.IsPure) : ∃ p, vectorState p = ω := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : DensityOperator H, ρ.toState = ω :=
    ⟨_, DensityOperator.toState_ofState hn⟩
  obtain ⟨v, hv, h⟩ := TraceClass.exists_rankOne_self_le ρ.2.1 fun h ↦ by
    simpa [TraceClass.toOperator_injective (h.trans (map_zero _).symm)] using ρ.2.2
  refine ⟨mk ℂ v hv, hp.eq_of_smul_le (pow_pos (norm_pos_iff.mpr hv) 2) fun A hA ↦ ?_⟩
  have h := TraceClass.trace_smul_nonneg hA (T := ρ.1 - TraceClass.rankOne v v) (by simpa using h)
  rw [smul_sub, map_sub, sub_nonneg, TraceClass.trace_smul_rankOne, ← TraceClass.trace_mulRight,
    ← DensityOperator.extend_toState, State.extend_apply] at h
  rw [← Complex.real_le_real, smul_eq_mul, Complex.ofReal_mul, ← State.extend_apply (vectorState _),
    extend_vectorState_mk, Complex.ofReal_pow, mul_div_cancel₀ _ (by simpa using hv)]
  exact h

/-- The pure normal states of a quantum system are the rays of its Hilbert space. -/
noncomputable def rayEquiv :
    ℙ ℂ H ≃ {ω : (quantum H).State // UpperScottContinuous ω ∧ ω.IsPure} :=
  .ofBijective (fun p ↦ ⟨vectorState p, upperScottContinuous_vectorState p, isPure_vectorState p⟩)
    ⟨fun _ _ h ↦ vectorState_inj.mp (congrArg Subtype.val h), fun ω ↦
      (exists_eq_vectorState_of_isPure ω.2.1 ω.2.2).imp fun _ ↦ Subtype.ext⟩

end QuantumMechanics
