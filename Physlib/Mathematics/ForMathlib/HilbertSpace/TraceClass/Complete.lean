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

The trace norm is the sum of the diagonal entries of the absolute value. Each finite part of this
sum is continuous in the operator norm. So if trace-class operators with trace norm at most `C`
converge in the operator norm, then the limit is trace class with trace norm at most `C`. A Cauchy
sequence in the trace norm converges in the operator norm. Applying this bound to its differences
shows that it converges in the trace norm.

## ii. Key results

- `ContinuousLinearMap.TraceClass.exists_norm_le_of_tendsto` : the trace norm is lower
  semicontinuous in the operator norm.
- `ContinuousLinearMap.TraceClass.instCompleteSpace` : the trace class is complete.

## iii. Table of contents

- A. Lower semicontinuity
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

/-! ## A. Lower semicontinuity -/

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
  have hfin (s : Finset w) : ∑ i ∈ s, (⟪b i, CFC.abs A (b i)⟫_ℂ).re ≤ C :=
    le_of_tendsto (((hcont s).tendsto A).comp hA)
      (hC.mono fun i ↦ (sum_le_hasSum s (fun j _ ↦ h0 _ j) (hasSum_norm (u i) b)).trans)
  have hT : A.IsTraceClass := by
    refine (IsTraceClass.iff_summable_abs b).mpr ?_
    refine (Complex.summable_ofReal.mpr (summable_of_sum_le (h0 A) hfin)).congr ?_
    intro i
    exact (nonneg_iff_isPositive.mp (CFC.abs_nonneg A)).isSymmetric.coe_re_inner_self_apply (b i)
  exact ⟨ofOperator A hT, rfl, hasSum_le_of_sum_le (hasSum_norm (ofOperator A hT) b) hfin⟩

/-! ## B. Completeness -/

/-- The tail of a Cauchy sequence is close to its operator-norm limit in the trace norm. -/
lemma exists_norm_sub_le {u : ℕ → TraceClass H} (hu : CauchySeq u) {A : H →L[ℂ] H}
    (hA : Tendsto (toOperator ∘ u) atTop (𝓝 A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∃ T : TraceClass H, toOperator T = A - toOperator (u n) ∧ ‖T‖ ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N, ?_⟩
  intro n hn
  refine exists_norm_le_of_tendsto (u := (u · - u n)) (l := atTop) ?_ ?_
  · simpa [Function.comp_def] using hA.sub_const (toOperator (u n))
  · filter_upwards [eventually_ge_atTop N] with m hm
    simpa [dist_eq_norm] using (hN m hm n hn).le

instance instCompleteSpace : CompleteSpace (TraceClass H) := by
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hu
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete
    (toOperatorL.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨N, hN⟩ := exists_norm_sub_le hu hA one_pos
  obtain ⟨T, hT, _⟩ := hN N le_rfl
  refine ⟨T + u N, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := exists_norm_sub_le hu hA (half_pos hε)
  refine ⟨M, ?_⟩
  intro n hn
  obtain ⟨S, hS, hSε⟩ := hM n hn
  rw [dist_comm, dist_eq_norm, show T + u N - u n = S from toOperator_injective (by simp [hT, hS])]
  exact hSε.trans_lt (half_lt_self hε)

end ContinuousLinearMap.TraceClass
