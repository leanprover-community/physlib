/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Duality

/-!
# Suprema of increasing families of operators

For a trace-class operator `T` the trace `tr (A T)` of an increasing family of operators `A`
converges to the trace of its supremum.

## i. Overview

If an increasing family of self-adjoint operators `A` has the supremum `B`, then `tr (A T)` tends
to `tr (B T)` for every trace-class operator `T`.

By the Banach–Alaoglu theorem a bounded family of operators `A` has a limit point `C` for which
`tr (A T)` approaches `tr (C T)` for every trace-class operator `T`. For an increasing family
every such limit point is the supremum.

Every positive operator is the supremum of a directed set of trace-class operators.

On a separable Hilbert space the supremum of a directed set of operators is already the supremum of
an increasing sequence in the set.

## ii. Key results

- `ContinuousLinearMap.TraceClass.le_of_tendsto_trace_smul` : limits of the traces `tr (A T)` for
  every trace-class operator `T` preserve the order of the operators `A`.
- `ContinuousLinearMap.TraceClass.tendsto_trace_smul_of_isLUB` : the trace `tr (A T)` of an
  increasing family of operators `A` converges to the trace of its supremum.
- `ContinuousLinearMap.TraceClass.exists_directedOn_isLUB` : every positive operator is the supremum
  of a directed set of trace-class operators.
- `ContinuousLinearMap.TraceClass.exists_monotone_isLUB` : on a separable Hilbert space a directed
  set of operators contains an increasing sequence with the same supremum.

## iii. Table of contents

- A. Limits preserve the order
- B. Increasing families converge to their supremum
- C. Positive operators as suprema of trace-class operators
- D. Increasing sequences on a separable Hilbert space

## iv. References

* None.

-/

@[expose] public section

open Filter Topology TopologicalSpace
open scoped ComplexOrder

namespace ContinuousLinearMap.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Limits preserve the order -/

/-- For families of operators `Aᵢ` and `Bᵢ` whose traces `tr (Aᵢ T)` and `tr (Bᵢ T)` tend to
`tr (C T)` and `tr (D T)` for every trace-class operator `T`, if eventually `Aᵢ ≤ Bᵢ`, then
`C ≤ D`. -/
lemma le_of_tendsto_trace_smul {ι : Type*} {l : Filter ι} [l.NeBot] {A B : ι → H →L[ℂ] H}
    {C D : H →L[ℂ] H}
    (hA : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (A i • T)) l (𝓝 (trace (C • T))))
    (hB : ∀ T : TraceClass H, Tendsto (fun i ↦ trace (B i • T)) l (𝓝 (trace (D • T))))
    (h : ∀ᶠ i in l, A i ≤ B i) : C ≤ D := by
  rw [← sub_nonneg, nonneg_iff_trace_smul_rankOne_nonneg]
  intro x
  have hx := (hB (rankOne x x)).sub (hA (rankOne x x))
  simp only [← map_sub, ← sub_smul] at hx
  exact ge_of_tendsto hx
    (h.mono fun i hi ↦ nonneg_iff_trace_smul_rankOne_nonneg.mp (sub_nonneg.mpr hi) x)

/-! ## B. Increasing families converge to their supremum -/

/-- Along an ultrafilter the traces `tr (Aᵢ T)` of a family of operators `Aᵢ` of eventually bounded
norm tend to `tr (C T)` for an operator `C`. This is the Banach–Alaoglu theorem. -/
lemma exists_tendsto_trace_smul {ι : Type*} {U : Ultrafilter ι} {A : ι → H →L[ℂ] H} {r : ℝ}
    (hA : ∀ᶠ i in U, ‖A i‖ ≤ r) : ∃ C : H →L[ℂ] H, ∀ T : TraceClass H,
      Tendsto (fun i ↦ trace (A i • T)) U (𝓝 (trace (C • T))) := by
  have hA' : ∀ᶠ i in U, StrongDual.toWeakDual (tracePairing (A i)) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r := by
    simpa [norm_tracePairing] using hA
  obtain ⟨φ, -, hφ⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℂ) 0 r).ultrafilter_le_nhds
    (U.map fun i ↦ StrongDual.toWeakDual (tracePairing (A i))) (le_principal_iff.mpr hA')
  obtain ⟨C, rfl⟩ := tracePairing_surjective (WeakDual.toStrongDual φ)
  rw [Ultrafilter.coe_map] at hφ
  exact ⟨C, fun T ↦ ((WeakDual.continuous_eval continuous_id T).tendsto _).comp hφ⟩

variable {ι : Type*} [Preorder ι] {A : ι → selfAdjoint (H →L[ℂ] H)}
  {B : selfAdjoint (H →L[ℂ] H)}

/-- If `tr (Aᵢ T)` tends to `tr (C T)` for every trace-class operator `T` along an increasing
family of self-adjoint operators `Aᵢ` with supremum `B`, then `C = B`. -/
lemma eq_of_isLUB_of_tendsto_trace_smul (hA : Monotone A) (hB : IsLUB (Set.range A) B)
    {l : Filter ι} [l.NeBot] (hl : l ≤ atTop) {C : H →L[ℂ] H}
    (hC : ∀ T : TraceClass H, Tendsto (fun i ↦ trace ((A i : H →L[ℂ] H) • T)) l
      (𝓝 (trace (C • T)))) : C = B := by
  have hup : C ≤ B := le_of_tendsto_trace_smul hC (fun _ ↦ tendsto_const_nhds)
    (.of_forall fun i ↦ hB.1 (Set.mem_range_self i))
  have hCsa : IsSelfAdjoint C := by
    simpa using (sub_nonneg.mpr hup).isSelfAdjoint.neg.add B.2
  have hC' : (⟨C, hCsa⟩ : selfAdjoint (H →L[ℂ] H)) ∈ upperBounds (Set.range A) := by
    rintro _ ⟨i, rfl⟩
    exact le_of_tendsto_trace_smul (fun _ ↦ tendsto_const_nhds) hC
      (Eventually.mono (hl (eventually_ge_atTop i)) fun _ hj ↦ hA hj)
  exact le_antisymm hup (hB.2 hC')

/-- If an increasing family of self-adjoint operators `Aᵢ` has the supremum `B`, then `tr (Aᵢ T)`
tends to `tr (B T)` for every trace-class operator `T`. -/
lemma tendsto_trace_smul_of_isLUB [Nonempty ι] (hA : Monotone A)
    (hB : IsLUB (Set.range A) B) (T : TraceClass H) :
    Tendsto (fun i ↦ trace ((A i : H →L[ℂ] H) • T)) atTop
      (𝓝 (trace ((B : H →L[ℂ] H) • T))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro U hU
  obtain ⟨C, hC⟩ := exists_tendsto_trace_smul (A := fun i ↦ (A i : H →L[ℂ] H))
    (Eventually.mono (hU (eventually_ge_atTop i₀)) fun i hi ↦
      IsSelfAdjoint.norm_le_max_of_le_of_le (Subtype.coe_le_coe.mpr (hA hi))
        (Subtype.coe_le_coe.mpr (hB.1 (Set.mem_range_self i))) (A i).2)
  rw [← eq_of_isLUB_of_tendsto_trace_smul hA hB hU hC]
  exact hC T

/-- If `tr (Aᵢ T)` tends to `tr (B T)` for every trace-class operator `T` along an increasing family
of self-adjoint operators `Aᵢ`, then `B` is the supremum of the family. -/
lemma isLUB_of_tendsto_trace_smul [IsDirectedOrder ι] [Nonempty ι] (hA : Monotone A)
    (h : ∀ T : TraceClass H, Tendsto (fun i ↦ trace ((A i : H →L[ℂ] H) • T)) atTop
      (𝓝 (trace ((B : H →L[ℂ] H) • T)))) : IsLUB (Set.range A) B := by
  refine ⟨Set.forall_mem_range.mpr ?_, ?_⟩
  · intro i
    exact le_of_tendsto_trace_smul (fun _ ↦ tendsto_const_nhds) h
      ((eventually_ge_atTop i).mono fun _ hj ↦ hA hj)
  · intro C hC
    exact le_of_tendsto_trace_smul h (fun _ ↦ tendsto_const_nhds) (.of_forall fun i ↦ hC ⟨i, rfl⟩)

/-! ## C. Positive operators as suprema of trace-class operators -/

/-- For a Hilbert basis `bᵢ` the positive operator `C⋆ C` is the supremum of the finite sums of the
rank-one operators `|C⋆ bᵢ⟩⟨C⋆ bᵢ|`. -/
lemma isLUB_sum_rankOne {ι : Type*} (b : HilbertBasis ι ℂ H) (C : H →L[ℂ] H) :
    IsLUB (Set.range fun s : Finset ι ↦ ∑ i ∈ s, (⟨InnerProductSpace.rankOne ℂ (star C (b i))
      (star C (b i)), (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint⟩ :
        selfAdjoint (H →L[ℂ] H))) ⟨star C * C, .star_mul_self C⟩ := by
  refine isLUB_of_tendsto_trace_smul (Finset.sum_mono_set_of_nonneg fun i ↦
    nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)) ?_
  intro T
  have h := hasSum_trace (mulRight (star C) (C • T)) b
  rw [trace_mulRight, ← mul_smul] at h
  simpa [HasSum, Finset.sum_smul, trace_rankOne_smul, star_eq_adjoint, adjoint_inner_left] using h

/-- Every positive operator is the supremum of a directed set of trace-class operators. -/
lemma exists_directedOn_isLUB {A : selfAdjoint (H →L[ℂ] H)} (hA : 0 ≤ A) :
    ∃ d : Set (selfAdjoint (H →L[ℂ] H)), d.Nonempty ∧ DirectedOn (· ≤ ·) d ∧
      (∀ B ∈ d, (B : H →L[ℂ] H).IsTraceClass) ∧ IsLUB d A := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Subtype.coe_le_coe.mpr hA)
  obtain rfl : A = ⟨star C * C, .star_mul_self C⟩ := Subtype.ext hC
  refine ⟨_, Set.range_nonempty _, directedOn_range.mpr (Monotone.directed_le ?_),
    Set.forall_mem_range.mpr ?_, isLUB_sum_rankOne b C⟩
  · exact Finset.sum_mono_set_of_nonneg fun i ↦
      nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self (star C (b i)))
  · intro s
    simp only [AddSubgroup.val_finsetSum]
    exact (traceClassIdeal H).sum_mem fun i _ ↦
      (rankOne (star C (b i)) (star C (b i))).isTraceClass

/-! ## D. Increasing sequences on a separable Hilbert space -/

/-- Self-adjoint operators are ordered by the values `⟪A x, x⟫`. -/
lemma le_iff_reApplyInnerSelf_le {A B : selfAdjoint (H →L[ℂ] H)} :
    A ≤ B ↔ ∀ x, (A : H →L[ℂ] H).reApplyInnerSelf x ≤ (B : H →L[ℂ] H).reApplyInnerSelf x := by
  rw [← Subtype.coe_le_coe, le_def, isPositive_def', and_iff_right (B.2.sub A.2)]
  simp [reApplyInnerSelf_apply, inner_sub_left]

/-- The values `⟪A x, x⟫` of a directed set of self-adjoint operators `A` come arbitrarily close to
the value of the supremum. -/
lemma exists_lt_reApplyInnerSelf {d : Set (selfAdjoint (H →L[ℂ] H))} (hd : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) (hB : IsLUB d B) (x : H) {r : ℝ}
    (hr : r < (B : H →L[ℂ] H).reApplyInnerSelf x) :
    ∃ A : d, r < (A : H →L[ℂ] H).reApplyInnerSelf x := by
  have := hdir.isDirectedOrder
  have := hd.to_subtype
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_trace_smul_of_isLUB
    (A := (Subtype.val : d → selfAdjoint (H →L[ℂ] H))) (B := B) (Subtype.val_monotone _)
    (Subtype.range_coe.symm ▸ hB) (rankOne x x))
  simp only [Function.comp_def, trace_smul_rankOne, ← RCLike.re_eq_complex_re,
    inner_re_symm (𝕜 := ℂ) x] at h
  exact (h.eventually (lt_mem_nhds hr)).exists

/-- On a separable Hilbert space a directed set of self-adjoint operators contains an increasing
sequence with the same supremum. -/
lemma exists_monotone_isLUB [SeparableSpace H] {d : Set (selfAdjoint (H →L[ℂ] H))}
    (hd : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d) (hB : IsLUB d B) :
    ∃ u : ℕ → selfAdjoint (H →L[ℂ] H), Monotone u ∧ (∀ n, u n ∈ d) ∧ IsLUB (Set.range u) B := by
  have := hdir.isDirectedOrder
  choose g hg using fun n m : ℕ ↦ exists_lt_reApplyInnerSelf hd hdir hB (denseSeq H n)
    (sub_lt_self _ (Nat.one_div_pos_of_nat (n := m)))
  choose c hl hr using fun A B : d ↦ exists_ge_ge A B
  let u : ℕ → d := Nat.rec (g 0 0) fun n A ↦ c A (g n.unpair.1 n.unpair.2)
  refine ⟨Subtype.val ∘ u, (Subtype.val_monotone _).comp (monotone_nat_of_le_succ fun n ↦ hl _ _),
    fun n ↦ (u n).2, Set.forall_mem_range.mpr fun n ↦ hB.1 (u n).2, ?_⟩
  intro C hC
  refine le_iff_reApplyInnerSelf_le.mpr fun x ↦ (denseRange_denseSeq H).induction_on x
    (isClosed_le (reApplyInnerSelf_continuous _) (reApplyInnerSelf_continuous _)) fun n ↦ ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hC' : (g n m : selfAdjoint (H →L[ℂ] H)) ≤ C := by
    simpa using (Subtype.coe_le_coe.mpr (hr (u (n.pair m)) (g (n.pair m).unpair.1
      (n.pair m).unpair.2))).trans (hC ⟨n.pair m + 1, rfl⟩)
  linarith [hg n m, le_iff_reApplyInnerSelf_le.mp hC' (denseSeq H n)]

end ContinuousLinearMap.TraceClass
