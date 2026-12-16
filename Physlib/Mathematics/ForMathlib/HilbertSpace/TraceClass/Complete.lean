/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Norm

/-!
# Completeness of the trace class

The trace class is complete in the trace norm.

## i. Overview

A Cauchy sequence in the trace norm also converges in the operator norm. A bound on the trace norm
survives such a limit. So the limit is trace class and the sequence converges to it in the trace
norm.

## ii. Key results

- `ContinuousLinearMap.TraceClass.exists_norm_le_of_tendsto` : a bound on the trace norm survives
  limits in the operator norm.
- `ContinuousLinearMap.TraceClass.instCompleteSpace` : the trace class is complete.

## iii. Table of contents

- A. Limits in the operator norm
- B. Completeness

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap.TraceClass

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Limits in the operator norm -/

/-- The trace norm is the sum of the diagonal entries of the absolute value. -/
lemma hasSum_norm (T : TraceClass H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ (⟪b i, CFC.abs (toOperator T) (b i)⟫_ℂ).re) ‖T‖ := by
  simpa [norm_eq_trace_abs] using (hasSum_trace T.abs b).mapL Complex.reCLM

/-- An operator-norm limit of trace-class operators with trace norm at most `C` is trace class
with trace norm at most `C`. -/
lemma exists_norm_le_of_tendsto {u : ι → TraceClass H} {l : Filter ι} [l.NeBot]
    {A : H →L[ℂ] H} {C : ℝ} (hA : Tendsto (toOperator ∘ u) l (𝓝 A))
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) : ∃ T : TraceClass H, toOperator T = A ∧ ‖T‖ ≤ C := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have h0 (B : H →L[ℂ] H) (i : w) : 0 ≤ (⟪b i, CFC.abs B (b i)⟫_ℂ).re :=
    (nonneg_iff_isPositive.mp (CFC.abs_nonneg B)).re_inner_nonneg_right _
  have hcont (s : Finset w) :
      Continuous fun B : H →L[ℂ] H ↦ ∑ i ∈ s, (⟪b i, CFC.abs B (b i)⟫_ℂ).re := by
    have := CFC.continuous_abs (A := H →L[ℂ] H)
    fun_prop
  have hfin (s : Finset w) : ∑ i ∈ s, (⟪b i, CFC.abs A (b i)⟫_ℂ).re ≤ C := by
    refine le_of_tendsto (((hcont s).tendsto A).comp hA) ?_
    filter_upwards [hC] with i hi
    exact (sum_le_hasSum s (fun j _ ↦ h0 _ j) (hasSum_norm (u i) b)).trans hi
  have hT : A.IsTraceClass := by
    refine (IsTraceClass.iff_summable_abs b).mpr ?_
    refine (Complex.summable_ofReal.mpr (summable_of_sum_le (h0 A) hfin)).congr ?_
    intro i
    exact (nonneg_iff_isPositive.mp (CFC.abs_nonneg A)).isSymmetric.coe_re_inner_self_apply (b i)
  exact ⟨ofOperator A hT, rfl, hasSum_le_of_sum_le (hasSum_norm (ofOperator A hT) b) hfin⟩

/-! ## B. Completeness -/

/-- The trace class is complete in the trace norm. -/
instance instCompleteSpace : CompleteSpace (TraceClass H) := by
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hu
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete (toOperatorL.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range
  obtain ⟨T, rfl, -⟩ := exists_norm_le_of_tendsto hA (.of_forall (Set.forall_mem_range.mp hC))
  refine ⟨T, Metric.nhds_basis_closedBall.tendsto_right_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have hm : ∀ᶠ m in atTop, ‖u m - u n‖ ≤ ε := by
    filter_upwards [eventually_ge_atTop N] with m hm
    simpa [dist_eq_norm] using (hN m hm n hn).le
  obtain ⟨S, hS, hSε⟩ := exists_norm_le_of_tendsto
    (by simpa [Function.comp_def] using hA.sub_const (toOperator (u n))) hm
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm,
    show T - u n = S from toOperator_injective (by simp [hS])]

end ContinuousLinearMap.TraceClass
