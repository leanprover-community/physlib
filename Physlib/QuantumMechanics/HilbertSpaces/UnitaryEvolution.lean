/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Channel.WeakContinuity
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
public import Physlib.QuantumMechanics.HilbertSpaces.Reversible

/-!
# Unitary evolution of quantum systems

The expectation values of a quantum system are continuous in time.

## i. Overview

A closed quantum system evolves by unitary operators `U t`. In the Heisenberg picture an observable
`A` becomes `(U t)⋆ A (U t)` at time `t`. If every state vector evolves continuously then every
expectation value in a density operator is continuous in time. The observables do not have to be
continuous in norm.

## ii. Key results

- `QuantumMechanics.isWeaklyContinuous_reversibleQuantumChannelEquiv_symm` : unitary evolution is
  weakly continuous in the density operators.

## iii. Table of contents

- A. Continuity of expectation values

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [TopologicalSpace ι]

/-! ## A. Continuity of expectation values -/

/-- If state vectors evolve continuously then the expectation values of all observables in all
density operators are continuous in time. -/
lemma isWeaklyContinuous_reversibleQuantumChannelEquiv_symm {U : ι → unitary 𝓑(H)}
    (hU : ∀ x, Continuous fun t ↦ (U t : 𝓑(H)) x) :
    Channel.IsWeaklyContinuous (Set.range (DensityOperator.toState (H := H)))
      fun t ↦ ((reversibleQuantumChannelEquiv H).symm ((U t)⁻¹ : unitary 𝓑(H)) :
        QuantumChannel H H).1 := by
  rintro A _ ⟨ρ, rfl⟩
  have h : Continuous fun t ↦ ((star (U t) * A * U t : 𝓑(H)) • ρ.1).trace := by
    refine TraceClass.continuous_trace_smul (C := ‖(A : 𝓑(H))‖₊) ?_ ?_ ρ.1
    · intro t
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, coe_nnNorm]
    · intro x y
      simpa [star_eq_adjoint, adjoint_inner_right] using
        (hU y).inner (𝕜 := ℂ) ((A : 𝓑(H)).continuous.comp (hU x))
  refine (Complex.continuous_re.comp h).congr fun t ↦ ?_
  rw [Function.comp_apply, DensityOperator.toState_apply, TraceClass.trace_mulRight,
    ← Channel.extend_apply, extend_reversibleQuantumChannelEquiv_symm, ← Unitary.star_eq_inv,
    ← Unitary.coe_star, star_star]

end QuantumMechanics
