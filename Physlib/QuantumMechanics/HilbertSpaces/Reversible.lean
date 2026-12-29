/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
public import Physlib.ProbabilisticTheory.CStarAlgebra.Reversible
public import Physlib.ProbabilisticTheory.Measurement.Distribution
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator

/-!
# Reversible quantum channels

The reversible quantum channels form the projective unitary group.

## i. Overview

A reversible quantum channel sends an observable `A` to `U A U⋆` for a unitary `U`, which is
unique up to a phase. So the reversible quantum channels form the projective unitary group of the
Hilbert space.

The channel `A ↦ U⋆ A U` evolves the state of a density operator `ρ` to the state of `U ρ U⋆`.

## ii. Key results

- `QuantumMechanics.ProjectiveUnitary` : unitaries up to a global phase.
- `QuantumMechanics.projectiveUnitaryEquiv` : the projective unitaries are the ⋆-automorphisms of
  the bounded operators.
- `QuantumMechanics.reversibleQuantumChannelEquiv` : the reversible quantum channels are the
  projective unitaries.
- `QuantumMechanics.extend_reversibleQuantumChannelEquiv_symm` : the reversible quantum channel
  of a unitary `U` sends `A` to `U A U⋆`.
- `QuantumMechanics.comap_toState_conj` : the channel `A ↦ U⋆ A U` evolves `ρ` to `U ρ U⋆`.
- `QuantumMechanics.distribution_conj` : a measurement of `U ρ U⋆` has the same outcomes as the
  measurement of `ρ` with the effects `U⋆ E(s) U`.

## iii. Table of contents

- A. The projective unitary group
- B. Reversible quantum channels
- C. Reversible evolution of density operators

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped ComplexOrder

namespace QuantumMechanics

variable? (H : Type*) [QuantumHilbertSpace H] =>
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The projective unitary group -/

/-- The projective unitary group of `H`, unitaries up to a global phase. -/
abbrev ProjectiveUnitary :=
  unitary 𝓑(H) ⧸ (Unitary.conjStarAlgAut ℂ 𝓑(H)).ker

/-- Every ⋆-automorphism of the bounded operators is conjugation by a unitary. -/
lemma conjStarAlgAut_surjective : Function.Surjective (Unitary.conjStarAlgAut ℂ 𝓑(H)) := by
  intro E
  obtain ⟨U, hU⟩ := E.eq_linearIsometryEquivConjStarAlgEquiv
    (NonUnitalStarAlgHom.isometry E E.injective).continuous
  refine ⟨Unitary.linearIsometryEquiv.symm U, ?_⟩
  rw [Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv]
  exact hU.symm

/-- The projective unitaries are the ⋆-automorphisms of the bounded operators. -/
noncomputable def projectiveUnitaryEquiv : ProjectiveUnitary H ≃* (𝓑(H) ≃⋆ₐ[ℂ] 𝓑(H)) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (conjStarAlgAut_surjective H)

/-! ## B. Reversible quantum channels -/

/-- The reversible quantum channels are the projective unitaries. -/
noncomputable def reversibleQuantumChannelEquiv : (QuantumChannel H H)ˣ ≃* ProjectiveUnitary H :=
  Channel.completelyPositiveUnitsEquiv.trans (projectiveUnitaryEquiv H).symm

/-- The reversible quantum channel of a unitary `U` sends `A` to `U A U⋆`. -/
lemma extend_reversibleQuantumChannelEquiv_symm (U : unitary 𝓑(H)) (A : 𝓑(H)) :
    ((reversibleQuantumChannelEquiv H).symm U : QuantumChannel H H).1.extend A =
      U * A * star (U : 𝓑(H)) :=
  Channel.extend_ofStarAlgHom_apply _ A

/-! ## C. Reversible evolution of density operators -/

variable {H}

/-- The density operator `U ρ U⋆` for a unitary `U`. -/
noncomputable def DensityOperator.conj (U : unitary 𝓑(H)) (ρ : DensityOperator H) :
    DensityOperator H :=
  ⟨.mulRight (star (U : 𝓑(H))) ((U : 𝓑(H)) • ρ.1), by
      simpa using star_right_conjugate_nonneg ρ.2.1 (U : 𝓑(H)), by
      simpa [TraceClass.trace_mulRight, smul_smul] using ρ.2.2⟩

/-- The channel `A ↦ U⋆ A U` of a unitary `U` evolves the state of a density operator `ρ` to the
state of `U ρ U⋆`. Both give the expectation value `tr (ρ U⋆ A U) = tr (U ρ U⋆ A)`. -/
lemma comap_toState_conj (U : unitary 𝓑(H)) (ρ : DensityOperator H) :
    ρ.toState.comap
      (Channel.reversibleOfStarAlgEquiv (Unitary.conjStarAlgAut ℂ 𝓑(H) (star U))).toChannel =
      (ρ.conj U).toState := by
  ext A
  have h : (ρ.conj U).1.mulRight (A : 𝓑(H)) =
      .mulRight (star (U : 𝓑(H)) * A) ((U : 𝓑(H)) • ρ.1) :=
    TraceClass.toOperator_injective (by simp [DensityOperator.conj, mul_assoc])
  have hA : star (U : 𝓑(H)) * A * U =
      Unitary.conjStarAlgAut ℂ 𝓑(H) (star U) (A : 𝓑(H)) := by
    simp [Unitary.conjStarAlgAut_apply]
  rw [State.comap_apply, DensityOperator.toState_apply, DensityOperator.toState_apply, h,
    TraceClass.trace_mulRight, TraceClass.trace_mulRight, smul_smul, hA]
  rfl

/-- An event with effect `E s` has the same probability `tr (U ρ U⋆ E s) = tr (ρ U⋆ E s U)` when the
density operator evolves and when the measurement evolves. -/
lemma distribution_conj {X : Type*} [MeasurableSpace X] (M : (quantum H).Measurement X)
    (U : unitary 𝓑(H)) (ρ : DensityOperator H) :
    M.distribution (ρ.conj U).toState (ρ.conj U).isNormal_toState =
      (M.map _ (Channel.reversibleOfStarAlgEquiv
        (Unitary.conjStarAlgAut ℂ 𝓑(H) (star U))).isNormal_toChannel).distribution
          ρ.toState ρ.isNormal_toState := by
  simp only [← comap_toState_conj]
  exact M.distribution_comap _ _

end QuantumMechanics
