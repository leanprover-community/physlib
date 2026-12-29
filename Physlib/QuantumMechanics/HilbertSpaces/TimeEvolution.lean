/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.NormalState

/-!
# Time evolution of quantum systems

Expectation values change continuously in time.

## i. Overview

In the Heisenberg picture a unitary operator `U` evolves an observable `A` to `U⋆ A U`. In the
Schrödinger picture it evolves a density operator `ρ` to `U ρ U⋆`. Both pictures give the same
expectation values `tr (ρ U⋆ A U) = tr (U ρ U⋆ A)`.

Let `U t` be the time evolution, for which every vector `U t x` depends continuously on the time
`t`. Then the expectation value of every observable depends continuously on `t` in every normal
state. The observable itself is in general not continuous in the operator norm when the
Hamiltonian is unbounded.

## ii. Key results

- `QuantumMechanics.heisenberg` : the evolution `A ↦ U⋆ A U` of observables.
- `QuantumMechanics.schrodinger` : the evolution `ρ ↦ U ρ U⋆` of density operators.
- `QuantumMechanics.comap_heisenberg_toState` : both pictures give the same expectation values.
- `QuantumMechanics.continuous_toState_heisenberg` : expectation values are continuous in time.
- `QuantumMechanics.continuous_toUltraweak_heisenberg` : observables evolve ultraweakly
  continuously.

## iii. Table of contents

- A. The Heisenberg and the Schrödinger picture
- B. Continuity in time

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The Heisenberg and the Schrödinger picture -/

/-- In the Heisenberg picture a unitary `U` evolves an observable `A` to `U⋆ A U`. -/
noncomputable def heisenberg (U : unitary 𝓑(H)) : Channel (quantum H) (quantum H) :=
  Channel.ofStarAlgHom (StarAlgHom.ofClass (Unitary.conjStarAlgAut ℂ 𝓑(H) (star U)))

@[simp]
lemma coe_heisenberg (U : unitary 𝓑(H)) (A : (quantum H).Observables) :
    (heisenberg U A : 𝓑(H)) = star (U : 𝓑(H)) * A * U :=
  (Channel.coe_ofStarAlgHom_apply _ A).trans (by simp [Unitary.conjStarAlgAut_apply])

/-- In the Schrödinger picture a unitary `U` evolves a density operator `ρ` to `U ρ U⋆`. -/
noncomputable def schrodinger (U : unitary 𝓑(H)) (ρ : DensityOperator H) : DensityOperator H :=
  ⟨.mulRight (star (U : 𝓑(H))) ((U : 𝓑(H)) • ρ.1), star_right_conjugate_nonneg ρ.2.1 _, by
    rw [TraceClass.trace_mulRight, smul_smul, Unitary.coe_star_mul_self, one_smul, ρ.2.2]⟩

/-- Both pictures give the same expectation values `tr (ρ U⋆ A U) = tr (U ρ U⋆ A)`. -/
lemma comap_heisenberg_toState (U : unitary 𝓑(H)) (ρ : DensityOperator H) :
    ρ.toState.comap (heisenberg U) = (schrodinger U ρ).toState := by
  ext A
  change ρ.toState (heisenberg U A) = _
  rw [DensityOperator.toState_apply, DensityOperator.toState_apply, coe_heisenberg,
    TraceClass.trace_mulRight, TraceClass.trace_mulRight]
  have h : (A : 𝓑(H)) • (schrodinger U ρ).1 =
      .mulRight (star (U : 𝓑(H))) (((A : 𝓑(H)) * U) • ρ.1) :=
    TraceClass.toOperator_injective (by simp [schrodinger, mul_assoc])
  rw [h, TraceClass.trace_mulRight, smul_smul, mul_assoc]

/-! ## B. Continuity in time -/

variable {ι : Type*} [TopologicalSpace ι] {U : ι → unitary 𝓑(H)}

/-- For a trace-class operator `T` the trace `tr (T U⋆ A U)` depends continuously on the time. -/
lemma continuous_trace_heisenberg (hU : ∀ x, Continuous fun t ↦ (U t : 𝓑(H)) x)
    (T : TraceClass H) (A : 𝓑(H)) :
    Continuous fun t ↦ ((star (U t : 𝓑(H)) * A * U t) • T).trace := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  have hs (t : ι) : ((star (U t : 𝓑(H)) * A * U t) • T).trace =
      ∑' n, ⟪(U t : 𝓑(H)) (y n), A ((U t : 𝓑(H)) (x n))⟫_ℂ := by
    rw [TraceClass.trace_eq_tsum (h.mul_left _)]
    simp [star_eq_adjoint, adjoint_inner_right]
  simp only [hs]
  refine continuous_tsum (fun n ↦ (hU _).inner (A.continuous.comp (hU _)))
    ((h.left.add h.right).mul_left ‖A‖) fun n t ↦ ?_
  have hn (z : H) : ‖(U t : 𝓑(H)) z‖ = ‖z‖ := (Unitary.linearIsometryEquiv (U t)).norm_map z
  grw [norm_inner_le_norm, A.le_opNorm, hn, hn]
  nlinarith [mul_nonneg (norm_nonneg A) (sq_nonneg (‖x n‖ - ‖y n‖)),
    mul_nonneg (norm_nonneg A) (add_nonneg (sq_nonneg ‖x n‖) (sq_nonneg ‖y n‖))]

/-- The expectation value of an observable `A` in a density operator `ρ` is continuous in time. -/
lemma continuous_toState_heisenberg (hU : ∀ x, Continuous fun t ↦ (U t : 𝓑(H)) x)
    (ρ : DensityOperator H) (A : (quantum H).Observables) :
    Continuous fun t ↦ ρ.toState (heisenberg (U t) A) := by
  refine (Complex.continuous_re.comp (continuous_trace_heisenberg hU ρ.1 A)).congr fun t ↦ ?_
  rw [DensityOperator.toState_apply, TraceClass.trace_mulRight, coe_heisenberg]
  rfl

/-- In the Heisenberg picture observables evolve ultraweakly continuously in time. -/
lemma continuous_toUltraweak_heisenberg (hU : ∀ x, Continuous fun t ↦ (U t : 𝓑(H)) x)
    (A : (quantum H).Observables) : Continuous fun t ↦ toUltraweak (heisenberg (U t) A) :=
  continuous_iff_continuousAt.mpr fun t ↦ tendsto_toUltraweak_iff.mpr fun ρ ↦
    (continuous_toState_heisenberg hU ρ A).tendsto t

end QuantumMechanics
