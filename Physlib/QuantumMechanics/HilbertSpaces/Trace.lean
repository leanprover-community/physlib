/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Density
public import Physlib.Mathematics.ForMathlib.HilbertSpace.Parseval
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState

/-!
# The trace of a quantum system

The trace is the weight for which density operators are densities.

## i. Overview

The trace `tr A = ∑ ⟪bᵢ, A bᵢ⟫` of a positive operator `A` is a weight. It does not depend on the
Hilbert basis `bᵢ` and it can be infinite. It is the sum of the pure states of the basis vectors.
The trace of a trace-class operator is the special case in which it is finite.

The trace is tracial, `tr (x⋆ x) = tr (x x⋆)`. The state of a density operator `ρ` has the density
`ρ` with respect to the trace because `tr (√ρ A √ρ) = tr (ρ A)`.

## ii. Key results

- `QuantumMechanics.traceWeight` : the trace of a positive operator.
- `QuantumMechanics.traceIn_eq` : the trace is the same in every Hilbert basis.
- `QuantumMechanics.isTracial_traceWeight` : `tr (x⋆ x) = tr (x x⋆)`.
- `QuantumMechanics.traceWeight_withDensity` : a density operator is a density with respect to the
  trace.

## iii. Table of contents

- A. The trace of a positive operator
- B. Density operators

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace ENNReal

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

/-! ## A. The trace of a positive operator -/

/-- The trace in a Hilbert basis `bᵢ` as the sum of the pure states `A ↦ ⟪bᵢ, A bᵢ⟫`. -/
noncomputable def traceIn (b : HilbertBasis ι ℂ H) : Weight (quantum H) :=
  .sum fun i ↦ (vectorState (.mk ℂ (b i) (b.orthonormal.ne_zero i))).toWeight

lemma traceIn_apply (b : HilbertBasis ι ℂ H) (A : PosCone (quantum H)) :
    traceIn b A = ∑' i, ENNReal.ofReal (⟪b i, (A.1.1 : 𝓑(H)) (b i)⟫_ℂ).re := by
  refine tsum_congr fun i ↦ congrArg ENNReal.ofReal ?_
  have h := extend_vectorState_mk (b i) (b.orthonormal.ne_zero i) A.1.1
  rw [State.extend_apply, b.orthonormal.1 i] at h
  simpa using congrArg Complex.re h

lemma traceIn_star_mul_self (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (x : 𝓑(H)) :
    traceIn b (PosCone.ofNonneg (star_mul_self_nonneg x)) =
      ∑' i, ∑' j, ENNReal.ofReal (‖⟪c j, x (b i)⟫_ℂ‖ ^ 2) := by
  rw [traceIn_apply]
  refine tsum_congr fun i ↦ ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (c.hasSum_norm_sq_inner _).summable,
    (c.hasSum_norm_sq_inner _).tsum_eq]
  exact congrArg ENNReal.ofReal (apply_norm_sq_eq_inner_adjoint_right x (b i)).symm

/-- The traces of `x⋆ x` and `x x⋆` agree, also in two different Hilbert bases. -/
lemma traceIn_comm (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (x : 𝓑(H)) :
    traceIn b (PosCone.ofNonneg (star_mul_self_nonneg x)) =
      traceIn c (PosCone.ofNonneg (mul_star_self_nonneg x)) := by
  have h := traceIn_star_mul_self c b (star x)
  simp only [star_star] at h
  rw [traceIn_star_mul_self b c, h, _root_.tsum_comm]
  simp only [star_eq_adjoint, adjoint_inner_right, norm_inner_symm]

/-- The trace is the same in every Hilbert basis. -/
lemma traceIn_eq (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) : traceIn b = traceIn c := by
  refine Weight.ext fun A ↦ ?_
  have hA := CFC.sqrt_mul_sqrt_self (A.1.1 : 𝓑(H)) A.2
  refine (Weight.congr_coe ?_).trans
    ((traceIn_comm b c (CFC.sqrt (A.1.1 : 𝓑(H)))).trans (Weight.congr_coe ?_))
  · exact (congrArg (· * _) (CFC.star_sqrt _) |>.trans hA).symm
  · exact congrArg (_ * ·) (CFC.star_sqrt _) |>.trans hA

/-- The trace `tr A = ∑ ⟪bᵢ, A bᵢ⟫` of a positive operator `A`. -/
noncomputable def traceWeight : Weight (quantum H) :=
  traceIn (exists_hilbertBasis ℂ H).choose_spec.choose

lemma traceWeight_eq_traceIn (b : HilbertBasis ι ℂ H) : traceWeight = traceIn b := traceIn_eq _ b

/-- The trace is tracial, `tr (x⋆ x) = tr (x x⋆)`. -/
lemma isTracial_traceWeight : (traceWeight (H := H)).IsTracial :=
  fun x ↦ traceIn_comm _ _ x

/-- The trace of a positive trace-class operator is finite and agrees with its trace. -/
lemma traceWeight_eq_trace {T : TraceClass H} (hT : 0 ≤ T.toOperator) :
    traceWeight (PosCone.ofNonneg hT) = ENNReal.ofReal T.trace.re := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  have h := (TraceClass.hasSum_trace T b).mapL Complex.reCLM
  rw [traceWeight_eq_traceIn b, traceIn_apply]
  refine (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ ?_) h.summable).symm.trans
    (congrArg ENNReal.ofReal h.tsum_eq)
  exact (Complex.le_def.mp ((nonneg_iff_isPositive.mp hT).inner_nonneg_right (b i))).1

/-! ## B. Density operators -/

/-- The state of a density operator `ρ` has the density `ρ` with respect to the trace,
`tr (√ρ A √ρ) = tr (ρ A)`. -/
lemma traceWeight_withDensity (ρ : DensityOperator H) :
    traceWeight.withDensity ρ.1.toOperator = ρ.toState.toWeight := by
  refine Weight.ext fun A ↦ ?_
  have hA := (CFC.sqrt_nonneg (A.1.1 : 𝓑(H))).isSelfAdjoint.conjugate_nonneg ρ.2.1
  rw [isTracial_traceWeight.withDensity_comm (PosCone.ofNonneg ρ.2.1) A, Weight.withDensity_apply]
  refine (traceWeight_eq_trace (T := .mulRight (CFC.sqrt (A.1.1 : 𝓑(H)))
    (CFC.sqrt (A.1.1 : 𝓑(H)) • ρ.1)) hA).trans ?_
  rw [← TraceClass.trace_smul_eq_sqrt A.2, ← TraceClass.trace_mulRight]
  exact congrArg _ (ρ.toState_apply A.1).symm

end QuantumMechanics
