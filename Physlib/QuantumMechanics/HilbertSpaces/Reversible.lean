/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
public import Physlib.ProbabilisticTheory.CStarAlgebra.Reversible
public import Physlib.QuantumMechanics.HilbertSpaces.Channel
public import Physlib.QuantumMechanics.HilbertSpaces.Trace

/-!
# Reversible quantum channels

The reversible quantum channels form the projective unitary group.

## i. Overview

A reversible quantum channel sends an observable `A` to `U A U⋆` for a unitary `U`, which is
unique up to a phase. So the reversible quantum channels form the projective unitary group of the
Hilbert space.

The reversible quantum channel `A ↦ U⋆ A U` evolves a density operator `ρ` to `U ρ U⋆`.

## ii. Key results

- `QuantumMechanics.ProjectiveUnitary` : unitaries up to a global phase.
- `QuantumMechanics.projectiveUnitaryEquiv` : the projective unitaries are the ⋆-automorphisms of
  the bounded operators.
- `QuantumMechanics.reversibleQuantumChannelEquiv` : the reversible quantum channels are the
  projective unitaries.
- `QuantumMechanics.extend_reversibleQuantumChannelEquiv_symm` : the reversible quantum channel
  of a unitary `U` sends `A` to `U A U⋆`.
- `QuantumMechanics.DensityOperator.comap_ofUnitary` : the channel `A ↦ U⋆ A U` evolves `ρ` to
  `U ρ U⋆`.
- `QuantumMechanics.DensityOperator.toState_ofUnitary` : `tr (ρ U⋆ A U) = tr (U ρ U⋆ A)`.

## iii. Table of contents

- A. The projective unitary group
- B. Reversible quantum channels
- C. The evolution of density operators

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap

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

/-! ## C. The evolution of density operators -/

variable {H}

namespace DensityOperator

/-- The density operator `U ρ U⋆`. -/
noncomputable def conj (U : unitary 𝓑(H)) (ρ : DensityOperator H) : DensityOperator H :=
  ⟨.mulRight (star (U : 𝓑(H))) ((U : 𝓑(H)) • ρ.1),
    by simpa using star_right_conjugate_nonneg ρ.2.1 (U : 𝓑(H)),
    by simpa [TraceClass.trace_mulRight, smul_smul] using ρ.2.2⟩

/-- The reversible channel `A ↦ U⋆ A U` evolves the density operator `ρ` to `U ρ U⋆`. -/
lemma comap_ofUnitary (U : unitary 𝓑(H)) (ρ : DensityOperator H) :
    ρ.comap (Channel.ofUnitary U).upperScottContinuous_toChannel = ρ.conj U := by
  refine toState_injective (State.toWeight_injective ?_)
  rw [toState_comap, State.toWeight_comap, ← traceWeight_withDensity, ← traceWeight_withDensity]
  exact isTracial_traceWeight.withDensity_comap_ofUnitary U (PosCone.ofNonneg ρ.2.1)

/-- The expectation value `tr (ρ U⋆ A U) = tr (U ρ U⋆ A)` is the same when the observable and when
the density operator evolves. -/
lemma toState_ofUnitary (U : unitary 𝓑(H)) (ρ : DensityOperator H) (A : (quantum H).Observables) :
    ρ.toState (Channel.ofUnitary U A) = (ρ.conj U).toState A := by
  rw [← comap_ofUnitary, toState_comap]
  rfl

end DensityOperator

end QuantumMechanics
