/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite partitions of unity on compact sets

A family of functions equal to one near their centres yields a finite partition on a compact
set by multiplying each function by the complements of its predecessors.

## i. Overview

The construction
works for bumps on a normed space and for bumps in manifold charts.

## ii. Key results

* `IsCompact.exists_finset_sum_mul_prod_eq_one`
* `IsCompact.exists_finset_contDiff_sum_eq_one`

## iii. Table of contents

- A. Finite partitions of unity on compact sets

## iv. References

* `Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension`
* `Mathlib.Analysis.Calculus.ContDiff.Operations`
-/

/-!
## A. Finite partitions of unity on compact sets
-/

public section

open Set Filter
open scoped Topology ContDiff

/-- A finite subcover by plateaux gives a sum equal to one by the ordered product formula. -/
lemma IsCompact.exists_finset_sum_mul_prod_eq_one {X R : Type*} [TopologicalSpace X]
    [LinearOrder X] [CommRing R] {K : Set X} (hK : IsCompact K) (b : X → X → R)
    (hb : ∀ x ∈ K, b x =ᶠ[𝓝 x] 1) :
    ∃ s : Finset X, (∀ x ∈ s, x ∈ K) ∧
      ∀ y ∈ K, ∑ x ∈ s, b x y * ∏ j ∈ s with j < x, (1 - b j y) = 1 := by
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover (fun x ↦ {y | b x y = 1}) hb
  refine ⟨s, hsK, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy : b x y = 1⟩ := mem_iUnion₂.1 (hs hy)
  rw [← sub_sub_cancel 1 (∑ x ∈ s, _), ← Finset.prod_one_sub_ordered,
    Finset.prod_eq_zero hx (sub_eq_zero.2 hxy.symm), sub_zero]

/-- Finitely many compactly supported smooth functions subordinate to prescribed neighbourhoods
sum to one on a compact subset of a finite-dimensional real normed space. -/
lemma IsCompact.exists_finset_contDiff_sum_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    (U : E → Set E) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (s : Finset E) (ψ : E → E → ℝ), (∀ x ∈ s, ContDiff ℝ ∞ (ψ x) ∧
      HasCompactSupport (ψ x) ∧ tsupport (ψ x) ⊆ U x) ∧ ∀ y ∈ K, ∑ x ∈ s, ψ x y = 1 := by
  classical
  let : LinearOrder E := linearOrderOfSTO WellOrderingRel
  have hb : ∀ x, ∃ f : ContDiffBump x, x ∈ K → tsupport f ⊆ U x := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU x hx)
      exact ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, fun _ ↦ by
        rw [ContDiffBump.tsupport_eq]
        exact h⟩
    · exact ⟨default, fun h ↦ absurd h hx⟩
  choose b hb using hb
  obtain ⟨s, hsK, hs⟩ := hK.exists_finset_sum_mul_prod_eq_one (fun x ↦ ⇑(b x))
    fun x _ ↦ (b x).eventuallyEq_one
  exact ⟨s, fun x y ↦ b x y * ∏ j ∈ s with j < x, (1 - b j y), fun x hx ↦
    ⟨(b x).contDiff.mul (contDiff_prod fun j _ ↦ contDiff_const.sub (b j).contDiff),
      (b x).hasCompactSupport.mul_right, tsupport_mul_subset_left.trans (hb x (hsK x hx))⟩, hs⟩
