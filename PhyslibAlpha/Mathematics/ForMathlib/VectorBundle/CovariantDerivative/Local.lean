/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.ContMDiffSection

/-!
# Local regularity of covariant derivatives

On a finite-dimensional real Hausdorff manifold, a covariant derivative that is `C^n` on a set
(`ContMDiffCovariantDerivativeOn`) is `C^n` on every open subset, for `n + 1 ≤ ∞`, and it sends
a section that is `C^{n+1}` at a point to one that is `C^n` there, for finite `n`.

## i. Overview

A bump function
turns the local section into a global one, and locality of covariant derivatives identifies the
two outputs near the point.

## ii. Key results

* `IsCovariantDerivativeOn.contMDiff_mono`: regularity restricts to open subsets.
* `IsCovariantDerivativeOn.contMDiffAt`, `CovariantDerivative.contMDiffAt`: regularity at a
  point.

## iii. Table of contents

- A. Local regularity of covariant derivatives

## iv. References

* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic`
-/

/-!
## A. Local regularity of covariant derivatives
-/

public section

open Bundle Filter Set
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)}
  {s t : Set M}

/-- A covariant derivative that is `C^n` on `s` is `C^n` on every open `t ⊆ s`. -/
lemma IsCovariantDerivativeOn.contMDiff_mono (hcov : IsCovariantDerivativeOn F cov s)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) (hts : t ⊆ s) (ht : IsOpen t)
    (hn : n + 1 ≤ ∞) : ContMDiffCovariantDerivativeOn F n cov t where
  contMDiff {σ} hσ := by
    intro x hx
    obtain ⟨τ, hτ, _, heq⟩ := hσ.exists_contMDiff_section_eq_nhds ht hx hn
    have hlocal := (hreg.contMDiff hτ.contMDiffOn x (hts hx)).contMDiffAt
      (mem_of_superset (ht.mem_nhds hx) hts)
    apply ContMDiffAt.contMDiffWithinAt
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [ht.mem_nhds hx, eventually_eventually_nhds.mpr heq] with y hy hτeq
    congr 1
    exact (hcov.mono hts).congr_of_eventuallyEq
      ((hσ y hy).contMDiffAt (ht.mem_nhds hy) |>.mdifferentiableAt (by simp))
      ((hτ y).mdifferentiableAt (by simp)) (ht.mem_nhds hy) (hτeq.mono fun _ h ↦ h.symm)

/-- A covariant derivative `C^n` on a neighbourhood of `x`, with `n` finite, sends a section
`C^{n+1}` at `x` to a section `C^n` at `x`. -/
lemma IsCovariantDerivativeOn.contMDiffAt [ContMDiffVectorBundle (n + 1) F V I]
    (hcov : IsCovariantDerivativeOn F cov s)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) {x : M} (hs : s ∈ 𝓝 x)
    {σ : Π x : M, V x} (hσ : CMDiffAt (n + 1) (T% σ) x) (hn : n + 1 < ∞) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
      (fun z ↦ TangentSpace I z →L[ℝ] V z))) x := by
  obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds hn.ne).mp hσ
  obtain ⟨t, htu, ht, hxt⟩ := mem_nhds_iff.mp (inter_mem hu hs)
  have hts : t ⊆ s := htu.trans inter_subset_right
  have hσt := hσu.mono (htu.trans inter_subset_left)
  exact ((hcov.contMDiff_mono hreg hts ht hn.le).contMDiff hσt x hxt).contMDiffAt
    (ht.mem_nhds hxt)

/-- A `C^n` covariant derivative, with `n` finite, sends a section `C^{n+1}` at `x` to a section
`C^n` at `x`. -/
lemma CovariantDerivative.contMDiffAt [ContMDiffVectorBundle (n + 1) F V I]
    (cov : CovariantDerivative I F V) [hreg : ContMDiffCovariantDerivative cov n]
    {x : M} {σ : Π x : M, V x} (hσ : CMDiffAt (n + 1) (T% σ) x) (hn : n + 1 < ∞) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
      (fun z ↦ TangentSpace I z →L[ℝ] V z))) x :=
  cov.isCovariantDerivativeOnUniv.contMDiffAt hreg.contMDiff Filter.univ_mem hσ hn
