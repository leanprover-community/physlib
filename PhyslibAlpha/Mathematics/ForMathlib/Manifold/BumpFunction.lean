/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.BumpFunction.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Bump functions on manifolds of finite regularity

A smooth bump in coordinates has the regularity of the manifold's chart transitions: on a `C^n`
manifold, `n ≤ ∞`, it is `C^n` (`SmoothBumpFunction.contMDiff_of_le`; the proof is that of
`SmoothBumpFunction.contMDiff`, with the regularity exposed).

## i. Overview

On a compact set finitely many
such bumps give a subordinate partition of unity (`Manifold.exists_finset_contMDiff_sum_eq_one`).
Over any nontrivially normed field,
a compactly supported `C^n` function on the model whose support meets `range I` inside the target
of an extended chart, pulled back by that chart and extended by zero, is `C^n` on a Hausdorff
manifold (`contMDiff_indicator_comp_extChartAt`).

## ii. Key results

* `SmoothBumpFunction.contMDiff_of_le`
* `IsCompact.exists_contMDiff_one_nhds`
* `tsupport_indicator_comp_extChartAt_subset`
* `hasCompactSupport_indicator_comp_extChartAt`
* `contMDiff_indicator_comp_extChartAt`

## iii. Table of contents

- A. Bump functions on manifolds of finite regularity

## iv. References

* `Mathlib.Geometry.Manifold.Algebra.Structures`
* `Mathlib.Geometry.Manifold.BumpFunction`
* `Mathlib.Geometry.Manifold.ContMDiff.Atlas`
-/

/-!
## A. Bump functions on manifolds of finite regularity
-/

public section

open Set Function Filter
open scoped Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ∞ω} [IsManifold I n M] {x : M}

/-- Coordinate bump functions inherit every nonanalytic degree of manifold regularity. -/
lemma SmoothBumpFunction.contMDiff_of_le (f : SmoothBumpFunction I x) (hn : n ≤ ∞) :
    ContMDiff I 𝓘(ℝ, ℝ) n f := by
  refine contMDiff_of_tsupport fun y hy ↦ ?_
  have hys := f.tsupport_subset_chartAt_source hy
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (f.eqOn_source.eventuallyEq_of_mem ((chartAt H x).open_source.mem_nhds hys))
  exact (f.contDiffAt.of_le hn).contMDiffAt.comp _ (contMDiffAt_extChartAt' hys)

/-- Finitely many `C^n` bumps, `n ≤ ∞`, summing to `1` on a compact set. -/
lemma Manifold.exists_finset_contMDiff_sum_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    [IsManifold I n M] [T2Space M] (hn : n ≤ ∞) {K : Set M} (hK : IsCompact K) (U : M → Set M)
    (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (s : Finset M) (ψ : M → M → ℝ), (∀ x ∈ s, ContMDiff I 𝓘(ℝ) n (ψ x) ∧
      HasCompactSupport (ψ x) ∧ tsupport (ψ x) ⊆ U x) ∧ ∀ y ∈ K, ∑ x ∈ s, ψ x y = 1 := by
  classical
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  choose b hb using (fun x ↦ (em (x ∈ K)).elim
    (fun hx ↦ ((SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU x hx)).imp
      fun _ h _ ↦ h.2)
    fun hx ↦ ⟨Classical.arbitrary _, fun h ↦ absurd h hx⟩ :
      ∀ x, ∃ f : SmoothBumpFunction I x, x ∈ K → tsupport f ⊆ U x)
  obtain ⟨s, hsK, hs⟩ := hK.exists_finset_sum_mul_prod_eq_one (fun x ↦ ⇑(b x))
    fun x _ ↦ (b x).eventuallyEq_one
  exact ⟨s, fun x y ↦ b x y * ∏ j ∈ s with j < x, (1 - b j y), fun x hx ↦
    ⟨((b x).contMDiff_of_le (n := n) hn).mul
      (contMDiff_finsetProd fun j _ ↦ contMDiff_const.sub
        ((b j).contMDiff_of_le (n := n) hn)),
    (b x).hasCompactSupport.mul_right, tsupport_mul_subset_left.trans (hb x (hsK x hx))⟩,
    hs⟩

/-- A compact set has a compactly supported cutoff equal to one on a neighborhood.
Finite chart covers suffice, even on a manifold with corners of finite regularity. -/
lemma IsCompact.exists_contMDiff_one_nhds (I : ModelWithCorners ℝ E H)
    {r : ℕ∞ω} [IsManifold I r M] (hr : r ≤ ∞) {K : Set M} (hK : IsCompact K) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) r χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨s, ψ, hψ, hsum⟩ := Manifold.exists_finset_contMDiff_sum_eq_one I hr hL
    (fun _ ↦ univ) (fun _ _ ↦ Filter.univ_mem)
  refine ⟨∑ i ∈ s, ψ i, contMDiff_finsetSum' fun i hi ↦ (hψ i hi).1,
    HasCompactSupport.finset_sum fun i hi ↦ (hψ i hi).2.1, ?_⟩
  intro x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp (hKL hx)] with y hy
  rw [Finset.sum_apply]
  exact hsum y hy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {x₀ : M}

/-- If `ψ` has compact support and `tsupport ψ ∩ range I` lies in the target of the extended chart
at `x₀`, the pullback of `ψ` by that chart, extended by zero, is supported in the chart preimage
of this set. -/
lemma tsupport_indicator_comp_extChartAt_subset {G : Type*} [Zero G] {ψ : E → G}
    (hψ : HasCompactSupport ψ) (hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target) :
    tsupport ((extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀)) ⊆
      (extChartAt I x₀).symm '' (tsupport ψ ∩ range I) :=
  closure_minimal (fun x hx => ⟨extChartAt I x₀ x,
      ⟨subset_tsupport _ (Set.indicator_apply_ne_zero.mp hx).2,
        extChartAt_target_subset_range x₀
          ((extChartAt I x₀).map_source (Set.indicator_apply_ne_zero.mp hx).1)⟩,
      (extChartAt I x₀).left_inv (Set.indicator_apply_ne_zero.mp hx).1⟩)
    ((hψ.isCompact.inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hψt)).isClosed

/-- If `ψ` has compact support and `tsupport ψ ∩ range I` lies in the target of the extended chart
at `x₀`, the pullback of `ψ` by that chart, extended by zero, has compact support. -/
lemma hasCompactSupport_indicator_comp_extChartAt {G : Type*} [Zero G] {ψ : E → G}
    (hψ : HasCompactSupport ψ) (hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target) :
    HasCompactSupport ((extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀)) :=
  ((hψ.isCompact.inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hψt)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_indicator_comp_extChartAt_subset hψ hψt)

/-- If `ψ` is `C^n` with compact support and `tsupport ψ ∩ range I` lies in the target of the
extended chart at `x₀`, the pullback of `ψ` by that chart, extended by zero, is `C^n`. -/
lemma contMDiff_indicator_comp_extChartAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {ψ : E → G} {n : ℕ∞ω} [IsManifold I n M] (hψ : ContDiff 𝕜 n ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ∩ range I ⊆ (extChartAt I x₀).target) :
    ContMDiff I 𝓘(𝕜, G) n ((extChartAt I x₀).source.indicator (ψ ∘ extChartAt I x₀)) :=
  contMDiff_of_tsupport fun x hx => by
    obtain ⟨z, hz, rfl⟩ := tsupport_indicator_comp_extChartAt_subset hψc hψt hx
    exact (hψ.contMDiff.contMDiffAt.comp _ (contMDiffAt_extChartAt' (by
      simpa only [extChartAt_source] using (extChartAt I x₀).map_target (hψt hz)))
      ).congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds
        ((extChartAt I x₀).map_target (hψt hz))) fun y hy => Set.indicator_of_mem hy _)
