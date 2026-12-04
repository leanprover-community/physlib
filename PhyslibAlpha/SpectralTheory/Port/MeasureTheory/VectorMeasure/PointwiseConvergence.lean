/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# Operator-valued measures for the topology of pointwise convergence

Use pointwise convergence to assemble operator-valued measures.

## i. Overview

Pointwise summation constructs vector measures with values in continuous linear
maps endowed with the strong operator topology.

## ii. Key results

- `PointwiseConvergenceCLM.hasSum_iff` characterizes summation on each vector.
- `VectorMeasure.ofPointwiseCLM` constructs the operator-valued measure.

## iii. Table of contents

- A. Pointwise summation
- B. Constructing vector measures

## iv. References

Ported from or4nge19/lgt-ym at `0671122046fa`,
`EuclideanQFT/ToMathlib/MeasureTheory/VectorMeasure/PointwiseConvergence.lean`, with the author's
permission.
-/

@[expose] public section

open Set Function

/-! ## A. Pointwise summation -/

namespace PointwiseConvergenceCLM

variable {ι 𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜₂ F]

/-- Summation in the strong operator topology is summation at each vector. -/
lemma hasSum_iff {f : ι → E →SLₚₜ[σ] F} {a : E →SLₚₜ[σ] F} :
    HasSum f a ↔ ∀ x : E, HasSum (f · x) (a x) := by
  classical
  simpa only [HasSum, sum_apply] using
    (tendsto_iff_forall_tendsto
      (a := fun s : Finset ι ↦ ∑ i ∈ s, f i) (a₀ := a)
      (p := (SummationFilter.unconditional ι).filter))

end PointwiseConvergenceCLM

/-! ## B. Constructing vector measures -/

namespace MeasureTheory.VectorMeasure

variable {α 𝕜₁ 𝕜₂ : Type*} [MeasurableSpace α] [NormedField 𝕜₁] [NormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂}
variable {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜₂ F]
  [ContinuousConstSMul 𝕜₂ F]

/-- A family of continuous linear maps that vanishes on `∅` and on nonmeasurable sets and is
countably additive after evaluation at each vector, is a vector measure for the topology of
pointwise convergence. -/
def ofPointwiseCLM (P : Set α → E →SL[σ] F) (h_empty : P ∅ = 0)
    (h_not_measurable : ∀ ⦃s : Set α⦄, ¬MeasurableSet s → P s = 0)
    (h_iUnion : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) → Pairwise (Disjoint on s) →
      ∀ x : E, HasSum (fun n => P (s n) x) (P (⋃ n, s n) x)) :
    VectorMeasure α (E →SLₚₜ[σ] F) where
  measureOf' s := (ContinuousLinearMap.toUniformConvergenceCLM _ _ {s | Set.Finite s}) (P s)
  empty' := by rw [h_empty]; rfl
  not_measurable' _ hs := by rw [h_not_measurable hs]; rfl
  m_iUnion' := fun {f} hs hdisj =>
    PointwiseConvergenceCLM.hasSum_iff.mpr fun x => h_iUnion f hs hdisj x

end MeasureTheory.VectorMeasure
