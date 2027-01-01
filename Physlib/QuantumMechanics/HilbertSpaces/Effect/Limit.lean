/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Supremum
public import Physlib.ProbabilisticTheory.CStarAlgebra.Effect
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState

/-!
# Limits of effects

Increasing effects of a quantum system converge to an effect.

## i. Overview

An effect gives the probability of an outcome in every state. The probabilities of increasing
effects increase and are at most one. So in the state of every density operator they converge to
the probability of a limit effect, the smallest effect above all of them.

The effects of countably many mutually exclusive outcomes add up to the effect that one of these
outcomes occurs.

## ii. Key results

- `ProbabilisticTheory.Effect.exists_isLUB_tendsto_apply` : increasing effects have a supremum and
  converge to it at every vector.
- `ProbabilisticTheory.Effect.isLUB_sum_iff_hasSum_apply` : effects add up to an effect exactly when
  they add up to it at every vector.

## iii. Table of contents

- A. Increasing effects converge
- B. Sums of effects

## iv. References

* None.

-/

@[expose] public section

open ContinuousLinearMap Filter QuantumMechanics Topology
open scoped ComplexOrder InnerProductSpace

namespace ProbabilisticTheory.Effect

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Preorder ι] [Nonempty ι] {f : (quantum H).Effect}

/-! ## A. Increasing effects converge -/

/-- The squared norm `‖e x‖²` is at most the expectation value `⟪x, e x⟫` of the effect `e`. -/
lemma norm_sq_apply_le (e : (quantum H).Effect) (x : H) :
    ‖(e : 𝓑(H)) x‖ ^ 2 ≤ (⟪x, (e : 𝓑(H)) x⟫_ℂ).re := by
  rw [apply_norm_sq_eq_inner_adjoint_right, ← star_eq_adjoint, e.1.2.star_eq]
  exact (Complex.le_def.mp (OrderHomClass.mono (vectorFunctional x) (mul_self_le e))).1

/-- Increasing effects with supremum `f` converge to `f x` at every vector `x`. -/
lemma tendsto_apply_of_isLUB {e : ι → (quantum H).Effect} (he : Monotone e)
    (h : IsLUB (Set.range fun i ↦ (e i : (quantum H).Observables)) f) (x : H) :
    Tendsto (fun i ↦ (e i : 𝓑(H)) x) atTop (𝓝 ((f : 𝓑(H)) x)) := by
  have hx := (TraceClass.tendsto_trace_smul_of_isLUB he h (TraceClass.rankOne x x)).const_sub
    ⟪x, (f : 𝓑(H)) x⟫_ℂ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ Real.le_sqrt_of_sq_le ?_)
    (by simpa using ((Complex.continuous_re.tendsto _).comp hx).sqrt))
  simpa [norm_sub_rev, inner_sub_right] using norm_sq_apply_le
    ⟨f.1 - (e i).1, sub_nonneg.mpr (h.1 ⟨i, rfl⟩), (sub_le_self _ (e i).2.1).trans f.2.2⟩ x

/-- An increasing family of observables that converges to `B` at every vector has the supremum
`B`. -/
lemma isLUB_of_tendsto_apply [IsDirectedOrder ι] {A : ι → (quantum H).Observables}
    {B : (quantum H).Observables} (hA : Monotone A)
    (h : ∀ x, Tendsto (fun i ↦ (A i : 𝓑(H)) x) atTop (𝓝 ((B : 𝓑(H)) x))) :
    IsLUB (Set.range A) B := by
  have key {C D : (quantum H).Observables} :
      (∀ x, ⟪x, (C : 𝓑(H)) x⟫_ℂ ≤ ⟪x, (D : 𝓑(H)) x⟫_ℂ) ↔ C ≤ D := by
    rw [← Subtype.coe_le_coe, ← sub_nonneg, TraceClass.nonneg_iff_trace_smul_rankOne_nonneg]
    simp [inner_sub_right]
  refine .of_image (f := fun (C : (quantum H).Observables) x ↦ ⟪x, (C : 𝓑(H)) x⟫_ℂ) key ?_
  rw [← Set.range_comp]
  exact isLUB_of_tendsto_atTop (fun _ _ hi ↦ key.mpr (hA hi))
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_const_nhds.inner (h x))

/-- Increasing effects have a supremum `f`, which is an effect, and converge to `f x` at every
vector `x`. -/
lemma exists_isLUB_tendsto_apply [IsDirectedOrder ι] {e : ι → (quantum H).Effect}
    (he : Monotone e) : ∃ f : (quantum H).Effect,
      IsLUB (Set.range fun i ↦ (e i : (quantum H).Observables)) f ∧
        ∀ x, Tendsto (fun i ↦ (e i : 𝓑(H)) x) atTop (𝓝 ((f : 𝓑(H)) x)) := by
  obtain ⟨C, hC⟩ := TraceClass.exists_tendsto_trace_smul (U := .of atTop)
    (A := fun i ↦ (e i : 𝓑(H)))
    (.of_forall fun i ↦ (CStarAlgebra.norm_le_one_iff_of_nonneg _ (e i).2.1).mpr (e i).2.2)
  have h0 : 0 ≤ C := TraceClass.le_of_tendsto_trace_smul (fun _ ↦ tendsto_const_nhds) hC
    (.of_forall fun i ↦ (e i).2.1)
  have hf := TraceClass.isLUB_of_tendsto_trace_smul (B := ⟨C, h0.isSelfAdjoint⟩) he
    (Ultrafilter.of_le _) hC
  exact ⟨⟨_, h0, hf.2 (Set.forall_mem_range.mpr fun i ↦ (e i).2.2)⟩, hf,
    tendsto_apply_of_isLUB he hf⟩

/-! ## B. Sums of effects -/

/-- Effects add up to the effect `f` exactly when they add up to `f x` at every vector `x`. -/
lemma isLUB_sum_iff_hasSum_apply {e : ℕ → (quantum H).Effect} :
    IsLUB (Set.range fun N ↦ ∑ n ∈ Finset.range N, (e n : (quantum H).Observables)) f ↔
      ∀ x, HasSum (fun n ↦ (e n : 𝓑(H)) x) ((f : 𝓑(H)) x) := by
  have hm := Finset.sum_mono_set_of_nonneg fun n ↦ (e n).2.1
  refine ⟨fun h x ↦ ?_, fun h ↦ isLUB_of_tendsto_apply (hm.comp Finset.range_mono)
    fun x ↦ by simpa using (h x).tendsto_sum_nat⟩
  rw [IsLUB, ← Function.comp_def (fun S ↦ ∑ n ∈ S, (e n : (quantum H).Observables)),
    hm.upperBounds_range_comp_tendsto_atTop tendsto_finset_range] at h
  simpa [HasSum] using tendsto_apply_of_isLUB (e := fun S : Finset ℕ ↦ ⟨∑ n ∈ S, (e n).1,
    Finset.sum_nonneg fun n _ ↦ (e n).2.1, (h.1 ⟨S, rfl⟩).trans f.2.2⟩) hm h x

end ProbabilisticTheory.Effect
