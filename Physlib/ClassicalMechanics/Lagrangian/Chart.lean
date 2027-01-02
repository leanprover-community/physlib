/-
Copyright (c) 2026 Michal Mogielnicki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Mogielnicki
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Physlib.ClassicalMechanics.Lagrangian.Basic
public import Physlib.Mathematics.ForMathlib.Cutoff

/-!
# Lagrangian systems in charts

The Lagrangian in a chart, and the action integrand of a curve read in a chart.

## i. Overview

A chart gives generalised coordinates `q` on the configuration space `M`. Both `q` and the
velocities `q̇` take values in a vector space `E`. In a chart the Lagrangian is a function
`L (t, q, q̇)`, with `t` measured from `t₀`, and the action integrand of a motion `q` is
`L (t, q t, q̇ t)`.

## ii. Key results

- `LagrangianSystem.chartLagrangian`: `L (t, q, q̇)` in a chart
- `LagrangianSystem.contDiffAt_chartLagrangian`: it is smooth over the chart target
- `LagrangianSystem.exists_contDiff_chartLagrangian_eq`: it agrees with a smooth `L` near a
  compact set
- `LagrangianSystem.exists_lagrangianSystem_coord_eq`: near a compact set, it is the Lagrangian of a
  system whose configuration space is the coordinate space `E`
- `LagrangianSystem.action_integrand_eq_chartLagrangian`: the action integrand in a chart is `L`
- `LagrangianSystem.action_integrand_eq_of_eventuallyEq`: the same for a curve chart-read near a
  time
- `LagrangianSystem.continuousAt_action_integrand`: the action integrand is continuous

## iii. Table of contents

- A. The Lagrangian in a chart
- B. The action integrand

## iv. References

* I. Terek, Introductory Variational Calculus on Manifolds. [ref: terek_variational_manifolds]
-/

@[expose] public section

open Topology
open scoped Manifold ContDiff
namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
variable? {M : Type*} [ConfigurationSpace I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

namespace LagrangianSystem

/-!
## A. The Lagrangian in a chart
-/

/-- The Lagrangian `L (t, q, q̇)` in the chart at `x`, with `q` and `q̇` in the coordinate space `E`
and `t` the time since `t₀`. It is meaningful only for `q` in the chart target. -/
noncomputable def chartLagrangian (S : LagrangianSystem I M) (x : M) (t₀ : Time) :
    ℝ × E × E → ℝ :=
  fun p ↦ S (p.1 +ᵥ t₀, tangentMap 𝓘(ℝ, E) I (extChartAt I x).symm
    (⟨p.2.1, p.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))

omit [BoundarylessManifold I M] in
/-- The Lagrangian in a chart is smooth in `(t, q, q̇)` for `q` in the chart target. -/
lemma contDiffAt_chartLagrangian [I.Boundaryless] (S : LagrangianSystem I M)
    (x : M) (t₀ : Time) {p : ℝ × E × E} (hp : p.2.1 ∈ (extChartAt I x).target) :
    ContDiffAt ℝ ∞ (S.chartLagrangian x t₀) p := by
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm p.2.1 :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds' hp)
  have hT : ContMDiffAt 𝓘(ℝ, E).tangent I.tangent ∞
      (tangentMap 𝓘(ℝ, E) I (extChartAt I x).symm) ⟨p.2.1, p.2.2⟩ :=
    ContMDiffAt.contMDiffAt_tangentMap (m := ∞) hsymm (by simp)
  have hι : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞
      (fun v : E × E ↦ (⟨v.1, v.2⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hφ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × E)) (𝓘(ℝ, ℝ).prod I.tangent) ∞
      (fun p : ℝ × E × E ↦ (p.1 +ᵥ t₀, tangentMap 𝓘(ℝ, E) I (extChartAt I x).symm
        (⟨p.2.1, p.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))) p :=
    (((Time.contMDiff_vadd t₀ ∞).comp contMDiff_fst).contMDiffAt).prodMk
      (hT.comp p (hι.contMDiffAt.comp p contMDiff_snd.contMDiffAt))
  have h := S.contMDiff.contMDiffAt.comp p hφ
  rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := E × E),
    chartedSpaceSelf_prod (H := ℝ) (H' := E × E), contMDiffAt_iff_contDiffAt] at h

omit [BoundarylessManifold I M] in
/-- For coordinates `q` near a compact set `K`, the Lagrangian in a chart equals some `L (t, q, q̇)`
smooth on the whole coordinate space `E`. -/
lemma exists_contDiff_chartLagrangian_eq [I.Boundaryless] [FiniteDimensional ℝ E]
    (S : LagrangianSystem I M) (x : M) (t₀ : Time) {K : Set E} (hK : IsCompact K)
    (hKx : K ⊆ (extChartAt I x).target) :
    ∃ (L : ℝ × E × E → ℝ) (N : Set E), IsOpen N ∧ K ⊆ N ∧ N ⊆ (extChartAt I x).target ∧
      ContDiff ℝ ∞ L ∧ ∀ p : ℝ × E × E, p.2.1 ∈ N → L p = S.chartLagrangian x t₀ p := by
  obtain ⟨χ, N, hχ, hNo, hKN, hNU, hχ1, hχ0⟩ :=
    hK.exists_cutoff (isOpen_extChartAt_target x) hKx
  refine ⟨fun p ↦ χ p.2.1 * S.chartLagrangian x t₀ p, N, hNo, hKN, hNU, ?_, fun p hp ↦ ?_⟩
  · exact contDiff_smul_of_cutoff (hχ.comp (contDiff_fst.comp contDiff_snd))
      (W := {p | p.2.1 ∈ (extChartAt I x).target})
      ((tsupport_comp_subset_preimage χ (continuous_fst.comp continuous_snd)).trans
        (Set.preimage_mono hχ0))
      fun p hp ↦ S.contDiffAt_chartLagrangian x t₀ hp
  · simp [hχ1 _ hp]

omit [BoundarylessManifold I M] in
/-- For coordinates `q` near a compact set `K`, the Lagrangian of `S` in the chart at `x` is that of
a system whose configuration space is the space `E` of generalised coordinates. -/
lemma exists_lagrangianSystem_coord_eq [I.Boundaryless] [FiniteDimensional ℝ E]
    (S : LagrangianSystem I M) (x : M) (t₀ : Time) {K : Set E} (hK : IsCompact K)
    (hKx : K ⊆ (extChartAt I x).target) :
    ∃ (S' : LagrangianSystem 𝓘(ℝ, E) E) (N : Set E), IsOpen N ∧ K ⊆ N ∧
      N ⊆ (extChartAt I x).target ∧
      ∀ p : ℝ × E × E, p.2.1 ∈ N → S'.coord t₀ p = S.chartLagrangian x t₀ p := by
  obtain ⟨L, N, hNo, hKN, hNt, hL, hLN⟩ := S.exists_contDiff_chartLagrangian_eq x t₀ hK hKx
  refine ⟨ofNormedSpace (fun p ↦ L (p.1 -ᵥ t₀, p.2)) ?_, N, hNo, hKN, hNt,
    fun p hp ↦ by simpa using hLN p hp⟩
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, ℝ) ∞ L := by
    rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := E × E),
      chartedSpaceSelf_prod (H := ℝ) (H' := E × E), contMDiff_iff_contDiff]
  exact h.comp (((Time.contMDiff_vsub t₀ ∞).comp contMDiff_fst).prodMk contMDiff_snd)

/-!
## B. The action integrand
-/

omit [BoundarylessManifold I M] in
/-- A motion with generalised coordinates `c` has action integrand `L (τ, c, ċ)`, with `L` the
Lagrangian in the chart and `τ` the time since `t₀`. -/
lemma action_integrand_eq_chartLagrangian [I.Boundaryless]
    (S : LagrangianSystem I M) (x : M) (t₀ : Time) {γ' : Time → M} {c : Time → E} {τ : ℝ}
    (hev : γ' =ᶠ[𝓝 (τ +ᵥ t₀)] (extChartAt I x).symm ∘ c)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (τ +ᵥ t₀))
    (hcx : c (τ +ᵥ t₀) ∈ (extChartAt I x).target) :
    S (τ +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I γ' ⟨τ +ᵥ t₀, (1 : ℝ)⟩) =
      S.chartLagrangian x t₀ (τ, c (τ +ᵥ t₀), deriv (fun σ : ℝ ↦ c (σ +ᵥ t₀)) τ) := by
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (c (τ +ᵥ t₀)) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds' hcx)
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := I) (f := c)
    (g := (extChartAt I x).symm) (⟨τ +ᵥ t₀, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) Time)
    (hsymm.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [Time.tangentMap_eq_of_eventuallyEq hev, h, Time.tangentMap_eq_deriv_vadd]
  rfl

omit [BoundarylessManifold I M] in
/-- `action_integrand_eq_chartLagrangian` with the coordinates `c` a function of the time since
`t₀`, and `L` any function equal to the Lagrangian in the chart for coordinates in a set `N`
containing `c τ`. -/
lemma action_integrand_eq_of_eventuallyEq [I.Boundaryless]
    (S : LagrangianSystem I M) (x : M) (t₀ : Time) {γ' : Time → M} {c : ℝ → E} {τ : ℝ}
    {L : ℝ × E × E → ℝ} {N : Set E}
    (hN : N ⊆ (extChartAt I x).target)
    (hLN : ∀ p : ℝ × E × E, p.2.1 ∈ N → L p = S.chartLagrangian x t₀ p) (hc : ContDiffAt ℝ ∞ c τ)
    (hcN : c τ ∈ N)
    (hev : γ' =ᶠ[𝓝 (τ +ᵥ t₀)] (extChartAt I x).symm ∘ fun t ↦ c (t -ᵥ t₀)) :
    S (τ +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I γ' ⟨τ +ᵥ t₀, (1 : ℝ)⟩) = L (τ, c τ, deriv c τ) := by
  have hc' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : Time ↦ c (t -ᵥ t₀)) (τ +ᵥ t₀) := by
    have : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c ((τ +ᵥ t₀) -ᵥ t₀) := by
      rw [vadd_vsub]
      exact contMDiffAt_iff_contDiffAt.2 hc
    exact this.comp (τ +ᵥ t₀) (Time.contMDiff_vsub t₀ ∞).contMDiffAt
  rw [S.action_integrand_eq_chartLagrangian x t₀ hev hc' (by rw [vadd_vsub]; exact hN hcN),
    hLN _ hcN]
  simp

omit [BoundarylessManifold I M] in
/-- The Lagrangian along a smooth motion is continuous in time. -/
lemma continuousAt_action_integrand [I.Boundaryless]
    (S : LagrangianSystem I M) (t₀ : Time) {γ' : Time → M} (hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ')
    (τ : ℝ) : ContinuousAt (fun τ : ℝ ↦
      S (τ +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I γ' ⟨τ +ᵥ t₀, (1 : ℝ)⟩)) τ := by
  set x := γ' (τ +ᵥ t₀)
  have h0 : γ' (τ +ᵥ t₀) ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hg := Time.contDiffAt_extChartAt_comp_vadd x t₀ (hγ' _) h0
  refine ContinuousAt.congr_of_eventuallyEq
    (f := fun σ : ℝ ↦ S.chartLagrangian x t₀ (σ, extChartAt I x (γ' (σ +ᵥ t₀)),
      deriv (fun σ' : ℝ ↦ extChartAt I x (γ' (σ' +ᵥ t₀))) σ)) ?_ ?_
  · exact (S.contDiffAt_chartLagrangian x t₀
      ((extChartAt I x).map_source h0)).continuousAt.comp_of_eq
      (continuousAt_id.prodMk (hg.continuousAt.prodMk
        (hg.derivWithin (m := 0) (by simp)).continuousAt)) rfl
  · have hmem : ∀ᶠ σ in 𝓝 τ, γ' (σ +ᵥ t₀) ∈ (extChartAt I x).source :=
      (hγ'.continuous.comp (Time.contMDiff_vadd t₀ ∞).continuous).continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds h0)
    refine hmem.mono fun _ h ↦ S.action_integrand_eq_chartLagrangian x t₀
      (c := fun t ↦ extChartAt I x (γ' t))
      ((hγ'.continuous.continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds h)).mono
          fun _ ht ↦ ((extChartAt I x).left_inv ht).symm)
      ((contMDiffAt_extChartAt' (by rwa [extChartAt_source] at h)).comp _ (hγ' _))
      ((extChartAt I x).map_source h)

end LagrangianSystem

end ClassicalMechanics
