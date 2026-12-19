/-
Copyright (c) 2026 Michal Mogielnicki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Mogielnicki
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutoff functions

Smooth cutoffs around a compact set.

## i. Overview

A compact subset of an open set in a finite-dimensional space has a smooth cutoff, `1` on a
neighbourhood of the subset and `0` near every point outside the open set.

## ii. Key results

- `IsCompact.exists_cutoff`
- `contDiff_smul_of_cutoff`
- `exists_contDiff_eventuallyEq`: smooth extension of a function from a compact set
- `IsCompact.exists_add_smul_mem`: a small bounded shift of a continuous map over a compact set
  stays in an open set
- `exists_contDiff_deriv_one`: a bounded smooth function, the identity to first order at `0`

## iii. Table of contents

- A. Cutoff functions
- B. Bounded smooth functions

## iv. References

* None.
-/

@[expose] public section

open Topology Metric
open scoped ContDiff

/-!
## A. Cutoff functions
-/

/-- A smooth cutoff which is `1` on a neighbourhood `N` of a compact set `K` inside an open set `U`
and has topological support inside `U`. -/
lemma IsCompact.exists_cutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (χ : X → ℝ) (N : Set X), ContDiff ℝ ∞ χ ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧
      (∀ y ∈ N, χ y = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (isOpen_thickening : IsOpen (thickening δ K)).isClosed_compl
    (isClosed_cthickening : IsClosed (cthickening (δ / 2) K))
    (disjoint_compl_left.mono_right (cthickening_subset_thickening' hδ (by linarith) K))
  have hsub : thickening (δ / 2) K ⊆ cthickening (δ / 2) K := thickening_subset_cthickening _ _
  refine ⟨χ, thickening (δ / 2) K, hχ, isOpen_thickening, self_subset_thickening (by positivity) K,
    hsub.trans ((cthickening_mono (by linarith) K).trans hδU), fun y hy ↦ (hχ1 _).1 (hsub hy),
    (closure_minimal (fun y hy ↦ ?_) isClosed_cthickening).trans hδU⟩
  by_contra h
  exact hy ((hχ0 _).1 fun h' ↦ h (thickening_subset_cthickening _ _ h'))

/-- `ρ • f` is smooth if `tsupport ρ ⊆ W` and `f` is smooth on `W`. -/
lemma contDiff_smul_of_cutoff {Y F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : Y → ℝ} (hρ : ContDiff ℝ ∞ ρ) {W : Set Y}
    (hρ0 : tsupport ρ ⊆ W) {f : Y → F} (hf : ∀ y ∈ W, ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ fun y ↦ ρ y • f y := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ tsupport ρ
  · exact hρ.contDiffAt.smul (hf y (hρ0 hy))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    simp [hz]

/-- A function smooth on an open set agrees, near each point of a compact subset, with a function
smooth everywhere. -/
lemma exists_contDiff_eventuallyEq {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {O K : Set X}
    (hO : IsOpen O) (hf : ∀ x ∈ O, ContDiffAt ℝ ∞ f x) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨ρ, N, hρ, hNo, hKN, -, hρ1, hρ0⟩ := hK.exists_cutoff hO hKO
  exact ⟨fun x ↦ ρ x • f x, contDiff_smul_of_cutoff hρ hρ0 hf, fun x hx ↦ by
    filter_upwards [hNo.mem_nhds (hKN hx)] with y hy
    simp [hρ1 _ hy]⟩

/-- A continuous `q` mapping a compact set `C` into an open set `N` stays in `N` under shifts
`r • v x` with `|r| ≤ ε` for small `ε`, for `v` bounded on `C`. -/
lemma IsCompact.exists_add_smul_mem {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set X} (hC : IsCompact C) {q : X → E} (hq : Continuous q) {v : X → E}
    {B : ℝ} (hv : ∀ x ∈ C, ‖v x‖ ≤ B) {N : Set E} (hN : IsOpen N) (hqN : ∀ x ∈ C, q x ∈ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ r ∈ Set.Icc (-ε) ε, q x + r • v x ∈ N := by
  obtain ⟨r₀, hr₀, hr₀N⟩ := (hC.image hq).exists_thickening_subset_open hN
    (Set.image_subset_iff.2 hqN)
  refine ⟨r₀ / (|B| + 1), by positivity, fun x hx r hr ↦ hr₀N ?_⟩
  rw [mem_thickening_iff]
  refine ⟨q x, ⟨x, hx, rfl⟩, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hr' : |r| ≤ r₀ / (|B| + 1) := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  calc |r| * ‖v x‖ ≤ r₀ / (|B| + 1) * |B| := by gcongr; exact (hv x hx).trans (le_abs_self _)
    _ < r₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg B]

/-!
## B. Bounded smooth functions
-/

/-- A smooth `σ : ℝ → ℝ` equal to the identity to first order at `0` (`σ 0 = 0`, `σ' 0 = 1`) that
never leaves `[-ε, ε]`, namely `ε * sin (s / ε)`. -/
lemma exists_contDiff_deriv_one {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ deriv σ 0 = 1 ∧ ∀ s, σ s ∈ Set.Icc (-ε) ε :=
  ⟨fun s ↦ ε * Real.sin (s / ε), by fun_prop, by simp, by simp; field_simp, fun s ↦ by
    constructor <;> nlinarith [Real.neg_one_le_sin (s / ε), Real.sin_le_one (s / ε)]⟩
