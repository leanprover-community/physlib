/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.AbsoluteValue
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The trace of a trace-class operator

The trace is the sum of the diagonal entries in any Hilbert basis.

## i. Overview

A trace-class operator is a sum of rank-one operators `T = ∑ |xₙ⟩⟨yₙ|`. Its diagonal entries sum to
`∑ ⟪yₙ, xₙ⟫` in every Hilbert basis, so the trace does not depend on the basis. In finite
dimensions it is the usual trace.

## ii. Key results

- `ContinuousLinearMap.TraceClass.trace` : the trace as a linear map.
- `ContinuousLinearMap.TraceClass.hasSum_trace` : the trace in any Hilbert basis.
- `ContinuousLinearMap.TraceClass.trace_eq_linearMap_trace` : the trace in finite dimensions.
- `ContinuousLinearMap.TraceClass.trace_star` : the trace of the adjoint.
- `ContinuousLinearMap.TraceClass.trace_rankOne_smul` : the trace against a rank-one operator.
- `ContinuousLinearMap.TraceClass.trace_mulRight` : cyclicity of the trace.
- `ContinuousLinearMap.TraceClass.trace_smul_nonneg` : positivity of the trace pairing.
- `ContinuousLinearMap.TraceClass.norm_trace_smul_le` : the bound `‖tr (A T)‖ ≤ tr |T| ‖A‖`.

## iii. Table of contents

- A. The trace
- B. Traces of products
- C. The bound by the absolute value

## iv. References

* None.

-/

@[expose] public section

open InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The trace -/

/-- The trace of a trace-class operator. -/
noncomputable def trace : TraceClass H →ₗ[ℂ] ℂ :=
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  { toFun T := ∑' i, ⟪b i, toOperator T (b i)⟫_ℂ
    map_add' S T := by
      simpa [inner_add_right] using
        (S.isTraceClass.summable_inner b).tsum_add (T.isTraceClass.summable_inner b)
    map_smul' z T := by
      simpa [inner_smul_right] using (T.isTraceClass.summable_inner b).tsum_mul_left z }

/-- The trace of a sum of rank-one operators `|xₙ⟩⟨yₙ|` is the sum of `⟪yₙ, xₙ⟫`. -/
lemma trace_eq_tsum {x y : κ → H} {T : TraceClass H} (h : HasRankOneSum x y (toOperator T)) :
    trace T = ∑' n, ⟪y n, x n⟫_ℂ :=
  (h.hasSum_inner _).tsum_eq

/-- The trace is the sum of the diagonal entries in any Hilbert basis. -/
lemma hasSum_trace (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ⟪b i, toOperator T (b i)⟫_ℂ) (trace T) := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  rw [trace_eq_tsum h]
  exact h.hasSum_inner b

/-- In finite dimensions the trace is the usual trace. -/
lemma trace_eq_linearMap_trace [FiniteDimensional ℂ H] (T : TraceClass H) :
    trace T = LinearMap.trace ℂ H (toOperator T).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)]
  refine (hasSum_trace T (stdOrthonormalBasis ℂ H).toHilbertBasis).unique ?_
  simpa using hasSum_fintype _

/-- The trace of the adjoint is the complex conjugate of the trace. -/
@[simp] lemma trace_star (T : TraceClass H) : trace (star T) = star (trace T) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  refine (hasSum_trace (star T) b).unique ?_
  simpa [star_eq_adjoint, adjoint_inner_right] using (hasSum_trace T b).star

/-! ## B. Traces of products -/

/-- The trace of `|x⟩⟨y| T` is the matrix element `⟪y, T x⟫`. -/
lemma trace_rankOne_smul (T : TraceClass H) (x y : H) :
    trace (rankOne ℂ x y • T) = ⟪y, toOperator T x⟫_ℂ := by
  obtain ⟨u, v, h⟩ := T.isTraceClass
  rw [trace_eq_tsum (T := rankOne ℂ x y • T) (h.mul_left _)]
  simpa [inner_smul_right, mul_comm] using
    (h.hasSum.mapL ((innerSL ℂ y).comp (apply ℂ H x))).tsum_eq

/-- The trace is cyclic. -/
lemma trace_mulRight (A : H →L[ℂ] H) (T : TraceClass H) :
    trace (mulRight A T) = trace (A • T) := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  rw [trace_eq_tsum (T := mulRight A T) (h.mul_right A), trace_eq_tsum (T := A • T) (h.mul_left A)]
  simp [adjoint_inner_left]

/-- The trace of `A T` is real for self-adjoint operators `A` and `T`. -/
lemma ofReal_re_trace_smul {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {T : TraceClass H}
    (hT : IsSelfAdjoint T) : ((trace (A • T)).re : ℂ) = trace (A • T) := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def, ← trace_star, ← trace_mulRight A T]
  have hT' : star (toOperator T) = toOperator T := congrArg toOperator hT
  exact congrArg trace (toOperator_injective (by
    rw [toOperator_star, map_smul, smul_eq_mul, star_mul, hA.star_eq, hT', toOperator_mulRight]))

/-- The trace of a positive operator is nonnegative. -/
lemma trace_nonneg {T : TraceClass H} (hT : 0 ≤ toOperator T) : 0 ≤ trace T := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  exact (hasSum_trace T b).nonneg fun i => (nonneg_iff_isPositive.mp hT).inner_nonneg_right (b i)

/-- The trace of `A T` is the trace of `√A T √A` for a positive operator `A`. -/
lemma trace_smul_eq_sqrt {A : H →L[ℂ] H} (hA : 0 ≤ A) (T : TraceClass H) :
    trace (A • T) = trace (mulRight (CFC.sqrt A) (CFC.sqrt A • T)) := by
  rw [trace_mulRight, smul_smul, CFC.sqrt_mul_sqrt_self A hA]

/-- The trace of a product of two positive operators is nonnegative. -/
lemma trace_smul_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {T : TraceClass H}
    (hT : 0 ≤ toOperator T) : 0 ≤ trace (A • T) := by
  rw [trace_smul_eq_sqrt hA]
  exact trace_nonneg ((CFC.sqrt_nonneg A).isSelfAdjoint.conjugate_nonneg hT)

/-! ## C. The bound by the absolute value -/

/-- The squares `‖√|T| bᵢ‖²` sum to the trace of `|T|` in every Hilbert basis `bᵢ`. -/
lemma hasSum_norm_sqrt_abs_sq (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ‖(CFC.sqrt (CFC.abs (toOperator T)) : H →L[ℂ] H) (b i)‖ ^ 2)
      (trace T.abs).re := by
  have hS := (CFC.sqrt_nonneg (CFC.abs (toOperator T))).isSelfAdjoint.adjoint_eq
  simpa only [apply_norm_sq_eq_inner_adjoint_right, hS, ← mul_def,
    CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _), toOperator_abs, Complex.reCLM_apply,
    RCLike.re_to_complex] using (hasSum_trace T.abs b).mapL Complex.reCLM

/-- The polar decomposition `T = V √|T| √|T|` writes `T` as the sum of the rank-one operators
`|V √|T| bᵢ⟩⟨√|T| bᵢ|` over a Hilbert basis `bᵢ`. -/
lemma hasRankOneSum_polarFactor (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasRankOneSum
      (polarFactor (toOperator T) ∘ (CFC.sqrt (CFC.abs (toOperator T)) : H →L[ℂ] H) ∘ b)
      ((CFC.sqrt (CFC.abs (toOperator T)) : H →L[ℂ] H) ∘ b) (toOperator T) := by
  have hS := (CFC.sqrt_nonneg (CFC.abs (toOperator T))).isSelfAdjoint.adjoint_eq
  have hs := (hasSum_norm_sqrt_abs_sq T b).summable
  have h := HasRankOneSum.of_hilbertBasis b hs
    (S := CFC.sqrt (CFC.abs (toOperator T))) (by rwa [hS])
  rw [hS, CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _)] at h
  have h' := h.mul_left (polarFactor (toOperator T))
  rwa [polarFactor_mul_abs] at h'

/-- The trace of `A T` is at most the trace of `|T|` times `‖A‖`. -/
lemma norm_trace_smul_le (A : H →L[ℂ] H) (T : TraceClass H) :
    ‖trace (A • T)‖ ≤ (trace T.abs).re * ‖A‖ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  have hA : ‖A * polarFactor (toOperator T)‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg A) (norm_polarFactor_le _))
  rw [trace_eq_tsum (T := A • T) ((hasRankOneSum_polarFactor T b).mul_left A)]
  refine tsum_of_norm_bounded ((hasSum_norm_sqrt_abs_sq T b).mul_right ‖A‖) fun i ↦ ?_
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((A * polarFactor (toOperator T)).le_of_opNorm_le hA _) (norm_nonneg _)).trans_eq ?_)
  simp only [Function.comp_apply]
  ring

end ContinuousLinearMap.TraceClass
