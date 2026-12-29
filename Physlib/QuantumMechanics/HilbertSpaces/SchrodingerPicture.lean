/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Reversible
public import Physlib.QuantumMechanics.HilbertSpaces.NormalState

/-!
# The Schrödinger picture of a quantum system

A normal channel evolves density operators.

## i. Overview

In the Heisenberg picture a channel `Φ` evolves the observables of a quantum system. In the
Schrödinger picture the density operator `ρ` evolves to a density operator `Φ⋆ ρ` with the same
expectation values `tr (Φ⋆ρ A) = tr (ρ Φ(A))`. Every normal channel has a Schrödinger picture.

For a unitary operator `U` the observable `A` evolves to `U⋆ A U` and the density operator `ρ`
evolves to `U ρ U⋆`.

## ii. Key results

- `QuantumMechanics.schrodinger` : the density operator `Φ⋆ ρ` after a normal channel `Φ`.
- `QuantumMechanics.trace_schrodinger` : both pictures give the same expectation values.
- `QuantumMechanics.schrodinger_heisenberg` : a unitary `U` evolves `ρ` to `U ρ U⋆`.

## iii. Table of contents

- A. Density operators after a channel
- B. Unitary evolution

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped ComplexOrder

namespace QuantumMechanics

variable? {H K : Type*} [QuantumHilbertSpace H] [QuantumHilbertSpace K] =>
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {Φ : Channel (quantum H) (quantum K)} (hΦ : UpperScottContinuous Φ)
  (ρ : DensityOperator K)

/-! ## A. Density operators after a channel -/

/-- The density operator `Φ⋆ ρ` of the system after the normal channel `Φ`. -/
noncomputable def schrodinger : DensityOperator H :=
  densityOperator (ρ.toState.comap Φ) (hΦ.comp ρ.upperScottContinuous_toState)

/-- The state of `Φ⋆ ρ` gives `A` the expectation value of `Φ A` in the state of `ρ`. -/
@[simp]
lemma toState_schrodinger : (schrodinger hΦ ρ).toState = ρ.toState.comap Φ :=
  toState_densityOperator _

/-- Both pictures give the same expectation values `tr (Φ⋆ρ A) = tr (ρ Φ(A))`. -/
lemma trace_schrodinger (A : 𝓑(H)) :
    ((schrodinger hΦ ρ).1.mulRight A).trace = (ρ.1.mulRight (Φ.extend A)).trace := by
  rw [← DensityOperator.extend_toState, toState_schrodinger, State.extend_comap,
    ← DensityOperator.extend_toState]
  rfl

/-! ## B. Unitary evolution -/

/-- A unitary `U` evolves an observable `A` to `U⋆ A U`. -/
noncomputable def heisenberg (U : unitary 𝓑(H)) : Channel (quantum H) (quantum H) :=
  Channel.ofStarAlgHom (StarAlgHom.ofClass (Unitary.conjStarAlgAut ℂ 𝓑(H) (star U)))

lemma extend_heisenberg (U : unitary 𝓑(H)) (A : 𝓑(H)) :
    (heisenberg U).extend A = star (U : 𝓑(H)) * A * U :=
  (Channel.extend_ofStarAlgHom_apply _ A).trans (by simp [Unitary.conjStarAlgAut_apply])

/-- Unitary evolution is normal. -/
lemma upperScottContinuous_heisenberg (U : unitary 𝓑(H)) :
    UpperScottContinuous (heisenberg U) :=
  (Channel.reversibleOfStarAlgEquiv
    (Unitary.conjStarAlgAut ℂ 𝓑(H) (star U))).upperScottContinuous_toChannel

/-- A unitary `U` evolves the density operator `ρ` to `U ρ U⋆`. -/
lemma schrodinger_heisenberg (U : unitary 𝓑(H)) (ρ : DensityOperator H) :
    (schrodinger (upperScottContinuous_heisenberg U) ρ).1 =
      .mulRight (star (U : 𝓑(H))) ((U : 𝓑(H)) • ρ.1) := by
  refine TraceClass.traceFunctional_injective (ContinuousLinearMap.ext fun A ↦ ?_)
  have h : A • TraceClass.mulRight (star (U : 𝓑(H))) ((U : 𝓑(H)) • ρ.1) =
      .mulRight (star (U : 𝓑(H))) ((A * U) • ρ.1) :=
    TraceClass.toOperator_injective (by simp [mul_assoc])
  rw [TraceClass.traceFunctional_apply, TraceClass.traceFunctional_apply, h,
    ← TraceClass.trace_mulRight, trace_schrodinger, extend_heisenberg, TraceClass.trace_mulRight,
    TraceClass.trace_mulRight, smul_smul, mul_assoc]

end QuantumMechanics
