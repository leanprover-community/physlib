/-
Copyright (c) 2026 Michal Mogielnicki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Mogielnicki
-/
module

public import Physlib.ClassicalMechanics.Lagrangian.Chart
public import Physlib.ClassicalMechanics.Lagrangian.FirstVariation
public import Physlib.Mathematics.ForMathlib.IsCompact
public import Physlib.Mathematics.VariationalCalculus.Interval

/-!
# Critical points and Euler-Lagrange equations

Critical points of the action are the solutions of the Euler-Lagrange equations.

## i. Overview

A smooth motion `γ` is a critical point of the action over `[t₀, t₁]` if every variation fixing the
endpoints leaves the action unchanged to first order (Hamilton's principle `δS = 0`).

Section A: the configuration space is a vector space `E`. For `t₀ ≠ t₁`, `γ` is a critical point iff
it solves the Euler-Lagrange equations.

Section B: the configuration space is a manifold `M`, with generalised coordinates `q` in a space
`E`. At a critical point, `q` solves the Euler-Lagrange equations strictly between `t₀` and `t₁`:
1. displacing `q` by a bump changes the action, to first order, by the integral of the
   Euler-Lagrange expression against the bump;
2. at a critical point this vanishes for every bump;
3. the fundamental lemma of the calculus of variations gives the equations.

The Lagrangian in a chart is defined only for `q` in the chart, so the equations use a system `S'`
on `E` with the same Lagrangian near the motion. The converse is not formalised.

## ii. Key results

- `LagrangianSystem.IsCriticalPoint`: critical points of the action
- `LagrangianSystem.isCriticalPoint_of_vsub_nonpos`: every smooth curve is critical over an empty
  or one-point interval
- `LagrangianSystem.isCriticalPoint_of_eulerLagrange_eq_zero`: equations imply criticality
- `LagrangianSystem.eulerLagrange_eq_zero_of_isCriticalPoint`: criticality implies equations
- `LagrangianSystem.isCriticalPoint_iff_eulerLagrange`: the two are equivalent
- `LagrangianSystem.eulerLagrange_eq_zero_of_isCriticalPoint_chart`: Euler-Lagrange equations in
  generalised coordinates, for a system on the coordinate space with the same Lagrangian nearby
- `LagrangianSystem.exists_eulerLagrange_eq_zero_of_isCriticalPoint_chart`: such a system exists

## iii. Table of contents

- A. Critical points
  - A.1. The definition
  - A.2. Euler-Lagrange equations
- B. Critical points in a chart
  - B.1. First variation in a chart
  - B.2. Euler-Lagrange equations in a chart

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics. [ref: arnold_mechanics]
* I. Terek, Introductory Variational Calculus on Manifolds. [ref: terek_variational_manifolds]
* L. D. Landau and E. M. Lifshitz, Mechanics. [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics

open Set Topology Metric intervalIntegral
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
variable? {M : Type*} [ConfigurationSpace I M] =>
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

namespace LagrangianSystem

/-!
## A. Critical points

### A.1. The definition
-/

section Definition

variable (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}

/-- Hamilton's principle `δS = 0`: `γ` is smooth, and every variation fixing the endpoints leaves
the action over `[t₀, t₁]` unchanged to first order. -/
def IsCriticalPoint (γ : Time → M) (t₀ t₁ : Time) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ h : Variation I γ t₀ t₁,
    HasDerivAt (fun s ↦ S.action (fun t ↦ h.toFun (s, t)) t₀ t₁) 0 0

omit [BoundarylessManifold I M] in
/-- For `t₁ ≤ t₀` the action is zero, so every smooth motion is a critical point. -/
lemma isCriticalPoint_of_vsub_nonpos (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h : t₁ -ᵥ t₀ ≤ 0) :
    S.IsCriticalPoint γ t₀ t₁ :=
  ⟨hγ, fun _ ↦ by simp [action_eq_zero_of_vsub_nonpos _ h, hasDerivAt_const]⟩

end Definition

/-!
### A.2. Euler-Lagrange equations
-/

section NormedSpace

variable (S : LagrangianSystem 𝓘(ℝ, E) E) {γ : Time → E} {t₀ t₁ : Time}

/-- A smooth motion in a vector space `E` solving the Euler-Lagrange equations strictly between `t₀`
and `t₁` is a critical point of the action. -/
lemma isCriticalPoint_of_eulerLagrange_eq_zero
    (hγ : ContDiff ℝ ∞ (fun σ : ℝ ↦ γ (σ +ᵥ t₀))) (hEq : ∀ τ ∈ Ioo 0 (t₁ -ᵥ t₀),
      eulerLagrange S t₀ (fun σ ↦ γ (σ +ᵥ t₀)) τ = 0) : S.IsCriticalPoint γ t₀ t₁ := by
  have hγ' := (Time.contMDiff_iff_contDiff_vadd γ t₀ ∞).2 hγ
  rcases le_or_gt (t₁ -ᵥ t₀) 0 with ht | ht
  · exact S.isCriticalPoint_of_vsub_nonpos hγ' ht
  refine ⟨hγ', fun h ↦ ?_⟩
  refine (S.hasDerivAt_action_variation h ht.le).congr_deriv ?_
  have hq : ContDiff ℝ ∞ (fun σ ↦ h.toFun (0, σ +ᵥ t₀)) :=
    h.contDiff_comp_vadd.comp (contDiff_const.prodMk contDiff_id)
  have hzero : ∀ τ ∈ Icc 0 (t₁ -ᵥ t₀), eulerLagrange S t₀ (fun σ ↦ h.toFun (0, σ +ᵥ t₀)) τ = 0 :=
    EqOn.of_subset_closure (g := fun _ ↦ 0) (fun τ hτ ↦ by
      refine (eulerLagrange_congr ?_).trans (hEq τ hτ)
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
      exact h.apply_zero σ ⟨hσ.1.le, hσ.2.le⟩)
      (contDiff_eulerLagrange hq).continuous.continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  refine (integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_).trans (by simp)
  rw [uIcc_of_le ht.le] at hτ
  simp [hzero τ hτ]

/-- For `t₀ ≠ t₁`, a critical point of the action in a vector space `E` solves the Euler-Lagrange
equations from `t₀` to `t₁`, endpoints included. -/
lemma eulerLagrange_eq_zero_of_isCriticalPoint (ht : t₁ -ᵥ t₀ ≠ 0)
    (hc : S.IsCriticalPoint γ t₀ t₁) : ∀ τ ∈ Icc 0 (t₁ -ᵥ t₀),
      eulerLagrange S t₀ (fun σ : ℝ ↦ γ (σ +ᵥ t₀)) τ = 0 := by
  rcases ht.lt_or_gt with ht | ht
  · exact fun τ hτ ↦ absurd (hτ.1.trans hτ.2) ht.not_ge
  refine eqOn_Icc_zero_of_integral_contDiff_smul_eq_zero
    (contDiff_eulerLagrange
      ((Time.contMDiff_iff_contDiff_vadd γ t₀ ∞).1 hc.1)).continuous.continuousOn ht
    fun ψ hψ hs w ↦ ?_
  obtain ⟨h, hh⟩ := Variation.exists_bump hc.1 hψ hs w
  have hq : (fun σ : ℝ ↦ h.toFun (0, σ +ᵥ t₀)) = fun σ : ℝ ↦ γ (σ +ᵥ t₀) := by
    funext σ; simp [hh]
  have hV (τ : ℝ) :
      fderiv ℝ (fun p : ℝ × ℝ ↦ h.toFun (p.1, p.2 +ᵥ t₀)) (0, τ) (1, 0) = ψ τ • w := by
    rw [← fderiv_curry_fst _ 0 τ (h.contDiff_comp_vadd.differentiable (by simp) _)]
    simpa [Function.curry, hh] using ((hasDerivAt_id (0 : ℝ)).smul_const (ψ τ • w)).deriv
  have hu := (S.hasDerivAt_action_variation h ht.le).unique (hc.2 h)
  simp only [hq, hV] at hu
  exact hu

/-- For `t₀ ≠ t₁`, a motion in a vector space `E` is a critical point of the action iff it is smooth
and solves the Euler-Lagrange equations. -/
lemma isCriticalPoint_iff_eulerLagrange (ht : t₁ -ᵥ t₀ ≠ 0) :
    S.IsCriticalPoint γ t₀ t₁ ↔ ContDiff ℝ ∞ (fun σ : ℝ ↦ γ (σ +ᵥ t₀)) ∧
      ∀ τ ∈ Icc 0 (t₁ -ᵥ t₀), eulerLagrange S t₀ (fun σ : ℝ ↦ γ (σ +ᵥ t₀)) τ = 0 :=
  ⟨fun hc ↦ ⟨(Time.contMDiff_iff_contDiff_vadd γ t₀ ∞).1 hc.1,
      S.eulerLagrange_eq_zero_of_isCriticalPoint ht hc⟩,
    fun h ↦ S.isCriticalPoint_of_eulerLagrange_eq_zero h.1 fun τ hτ ↦
      h.2 τ (Ioo_subset_Icc_self hτ)⟩

end NormedSpace

/-!
## B. Critical points in a chart
-/

/-!
### B.1. First variation in a chart
-/

omit [BoundarylessManifold I M] in
/-- Displacing a motion `γ` changes the action integrand equally on the configuration space and in
generalised coordinates. `γs s` is the displaced motion, `Hc (s, ·)` its coordinates in the space
`E`, and `S'` a system on `E` with the Lagrangian of `S` in the chart. The integrands agree where
`γ` is displaced, and are independent of `s` elsewhere. -/
private lemma action_integrand_sub_eq [I.Boundaryless] (S : LagrangianSystem I M) (x : M)
    {γ : Time → M} {t₀ : Time} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {S' : LagrangianSystem 𝓘(ℝ, E) E} {N : Set E} (hN : N ⊆ (extChartAt I x).target)
    (hLN : ∀ p : ℝ × E × E, p.2.1 ∈ N → S'.coord t₀ p = S.chartLagrangian x t₀ p)
    {q : ℝ → E} {C : Set ℝ}
    (hCs : ∀ τ ∈ C, γ (τ +ᵥ t₀) ∈ (extChartAt I x).source)
    (hqC : ∀ τ ∈ C, q =ᶠ[𝓝 τ] fun σ ↦ extChartAt I x (γ (σ +ᵥ t₀))) {ψ : ℝ → ℝ}
    (hsC : tsupport ψ ⊆ C) (w : E) {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    {Hc : ℝ × ℝ → E} (hH : ContDiff ℝ ∞ Hc) (hHdef : ∀ s τ, Hc (s, τ) = q τ + σ s • (ψ τ • w))
    (hεN : ∀ s, ∀ τ ∈ C, q τ + σ s • (ψ τ • w) ∈ N) (γs : ℝ → Time → M)
    (hoff : ∀ s τ, τ ∉ tsupport ψ → γs s (τ +ᵥ t₀) = γ (τ +ᵥ t₀))
    (hsymm : ∀ s τ, γ (τ +ᵥ t₀) ∈ (extChartAt I x).source → γs s (τ +ᵥ t₀) =
      (extChartAt I x).symm (extChartAt I x (γ (τ +ᵥ t₀)) + σ s • (ψ τ • w))) (s τ : ℝ) :
    S (τ +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I (γs s) ⟨τ +ᵥ t₀, (1 : ℝ)⟩) -
        S'.coord t₀ (τ, Hc (s, τ), fderiv ℝ Hc (s, τ) (0, 1)) =
      S (τ +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I (γs 0) ⟨τ +ᵥ t₀, (1 : ℝ)⟩) -
        S'.coord t₀ (τ, Hc (0, τ), fderiv ℝ Hc (0, τ) (0, 1)) := by
  have hd (s' τ' : ℝ) : deriv (fun σ' ↦ Hc (s', σ')) τ' = fderiv ℝ Hc (s', τ') (0, 1) := by
    rw [← fderiv_apply_one_eq_deriv]
    exact fderiv_curry_snd Hc s' τ' (hH.differentiable (by simp) _) 1
  by_cases hτ : τ ∈ tsupport ψ
  · have hon (s' : ℝ) : S (τ +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I (γs s') ⟨τ +ᵥ t₀, (1 : ℝ)⟩) =
        S'.coord t₀ (τ, Hc (s', τ), fderiv ℝ Hc (s', τ) (0, 1)) := by
      rw [← hd]
      refine S.action_integrand_eq_of_eventuallyEq x t₀ hN hLN
        (hH.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
        (by simpa [hHdef] using hεN s' τ (hsC hτ)) ?_
      filter_upwards [(hγ.continuous.continuousAt).eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds (hCs τ (hsC hτ))),
        Time.eventually_vsub t₀ (hqC τ (hsC hτ))] with t ht1 ht2
      have e := hsymm s' (t -ᵥ t₀) (by rwa [vsub_vadd])
      rw [vsub_vadd] at e
      simp only [Function.comp, id, hHdef]
      rw [e, ht2, vsub_vadd]
    simp [hon s, hon 0]
  · have hnb : ∀ᶠ σ' in 𝓝 τ, σ' ∉ tsupport ψ := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hτ
    have hevs (s' : ℝ) : γs s' =ᶠ[𝓝 (τ +ᵥ t₀)] γ := by
      filter_upwards [Time.eventually_vsub t₀ hnb] with t' ht'
      simpa only [vsub_vadd] using hoff s' (t' -ᵥ t₀) ht'
    have hHev : (fun σ' ↦ Hc (s, σ')) =ᶠ[𝓝 τ] fun σ' ↦ Hc (0, σ') := by
      filter_upwards [hnb] with σ' hσ'
      simp [hHdef, image_eq_zero_of_notMem_tsupport hσ', hσ0]
    rw [Time.tangentMap_eq_of_eventuallyEq (hevs s), Time.tangentMap_eq_of_eventuallyEq (hevs 0),
      hHev.eq_of_nhds, ← hd, ← hd, hHev.deriv_eq]

omit [BoundarylessManifold I M] in
/-- Hamilton's principle in generalised coordinates: at a critical point `γ`, the Euler-Lagrange
expression integrates to zero against any displacement `ψ τ • w`, with `w` in the coordinate space
`E` and `ψ` supported in a compact set `C` of times. `q` gives the coordinates of `γ` near `C`, and
`S'` is a system on `E` with the Lagrangian of `S` in the chart near `q`. -/
private lemma integral_eulerLagrange_eq_zero_of_isCriticalPoint_chart [I.Boundaryless]
    (S : LagrangianSystem I M) (x : M) {γ : Time → M} {t₀ t₁ : Time}
    (hc : S.IsCriticalPoint γ t₀ t₁) (hT : 0 ≤ t₁ -ᵥ t₀)
    {S' : LagrangianSystem 𝓘(ℝ, E) E} {N : Set E} (hNo : IsOpen N)
    (hN : N ⊆ (extChartAt I x).target)
    (hLN : ∀ p : ℝ × E × E, p.2.1 ∈ N → S'.coord t₀ p = S.chartLagrangian x t₀ p) {q : ℝ → E}
    (hq : ContDiff ℝ ∞ q) {C : Set ℝ} (hC : IsCompact C)
    (hCs : ∀ τ ∈ C, γ (τ +ᵥ t₀) ∈ (extChartAt I x).source)
    (hqC : ∀ τ ∈ C, q =ᶠ[𝓝 τ] fun σ ↦ extChartAt I x (γ (σ +ᵥ t₀))) (hqN : ∀ τ ∈ C, q τ ∈ N)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ioo 0 (t₁ -ᵥ t₀))
    (hsC : tsupport ψ ⊆ C) (w : E) :
    ∫ τ in (0 : ℝ)..(t₁ -ᵥ t₀), eulerLagrange S' t₀ q τ (ψ τ • w) = 0 := by
  have hψc : HasCompactSupport ψ := hC.of_isClosed_subset (isClosed_tsupport ψ) hsC
  obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ.continuous
  obtain ⟨ε, hε, hεN⟩ := hC.exists_add_smul_mem hq.continuous (v := fun τ ↦ ψ τ • w)
    (B := B * ‖w‖)
    (fun τ _ ↦ (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (hB τ) (norm_nonneg w)))
    hNo hqN
  obtain ⟨h, σ, hσ, hσ0, hσ'0, hσε, hoff, hsymm⟩ := Variation.exists_chart_bump x hc.1 hψ hs
    (fun τ hτ ↦ hCs τ (hsC hτ)) w hε
    (fun τ hτ r hr ↦ hN ((hqC τ (hsC hτ)).eq_of_nhds ▸ hεN τ (hsC hτ) r hr))
  have hD : HasDerivAt (fun s ↦ S.action (fun t ↦ h.toFun (s, t)) t₀ t₁)
      (∫ τ in (0 : ℝ)..(t₁ -ᵥ t₀), eulerLagrange S' t₀ q τ (ψ τ • w)) 0 := by
    set Hc : ℝ × ℝ → E := fun p ↦ q p.2 + σ p.1 • (ψ p.2 • w) with hHc
    have hH : ContDiff ℝ ∞ Hc := by fun_prop
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ (hs h').1.false
    have hψT : ψ (t₁ -ᵥ t₀) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ (hs h').2.false
    have hvar := hasDerivAt_integral_variation S' t₀ hH (t₁ -ᵥ t₀)
      (fun s ↦ by simp [hHc, hψ0]) fun s ↦ by simp only [hHc, hψT, zero_smul, smul_zero, add_zero]
    have hV (τ : ℝ) : fderiv ℝ Hc (0, τ) (1, 0) = ψ τ • w := by
      rw [← fderiv_curry_fst Hc 0 τ (hH.differentiable (by simp) _) 1, fderiv_apply_one_eq_deriv]
      simp [Function.curry, hHc, deriv_smul_const (hσ.differentiable (by simp) 0), hσ'0]
    rw [show (fun σ' : ℝ ↦ Hc (0, σ')) = q from funext fun σ' ↦ by simp [hHc, hσ0]] at hvar
    simp only [hV] at hvar
    simp_rw [fun s ↦ S.action_eq_intervalIntegral (γ := fun t ↦ h.toFun (s, t)) hT]
    set G : ℝ → ℝ → ℝ := fun s τ ↦ S (τ +ᵥ t₀,
      tangentMap 𝓘(ℝ, ℝ) I (fun t ↦ h.toFun (s, t)) ⟨τ +ᵥ t₀, (1 : ℝ)⟩)
    set Gh : ℝ → ℝ → ℝ := fun s τ ↦ S'.coord t₀ (τ, Hc (s, τ), fderiv ℝ Hc (s, τ) (0, 1))
    have hG0 : IntervalIntegrable (G 0) MeasureTheory.volume 0 (t₁ -ᵥ t₀) :=
      (continuous_iff_continuousAt.2 fun τ ↦ S.continuousAt_action_integrand t₀
        (h.toFun.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) τ).intervalIntegrable _ _
    have hGh (s : ℝ) : IntervalIntegrable (Gh s) MeasureTheory.volume 0 (t₁ -ᵥ t₀) :=
      ((contDiff_action_integrand S' t₀ hH).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hkey (s τ : ℝ) : G s τ - Gh s τ = G 0 τ - Gh 0 τ :=
      S.action_integrand_sub_eq x hc.1 hN hLN hCs hqC hsC w hσ0 hH (fun s τ ↦ rfl)
        (fun s τ hτ ↦ hεN τ hτ (σ s) (hσε s)) (fun s t ↦ h.toFun (s, t)) hoff hsymm s τ
    exact hasDerivAt_intervalIntegral_of_sub_eq hG0 hGh hkey hvar
  exact hD.unique (hc.2 h)

/-!
### B.2. Euler-Lagrange equations in a chart
-/

omit [BoundarylessManifold I M] in
/-- Euler-Lagrange equations in generalised coordinates: the coordinates `q` of a critical point
satisfy `∂L/∂q - d/dt ∂L/∂q̇ = 0` at any time `τ₀` strictly between the endpoints. `L` is the
Lagrangian of a system `S'` on the coordinate space `E`, equal to that of `S` in the chart near
`q τ₀`; `exists_lagrangianSystem_coord_eq` supplies one. -/
lemma eulerLagrange_eq_zero_of_isCriticalPoint_chart [I.Boundaryless] [FiniteDimensional ℝ E]
    (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}
    (hc : S.IsCriticalPoint γ t₀ t₁) (x : M) {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo 0 (t₁ -ᵥ t₀))
    (hx : γ (τ₀ +ᵥ t₀) ∈ (extChartAt I x).source) (S' : LagrangianSystem 𝓘(ℝ, E) E)
    {N : Set E} (hNo : IsOpen N) (hqN : extChartAt I x (γ (τ₀ +ᵥ t₀)) ∈ N)
    (hS' : ∀ p : ℝ × E × E, p.2.1 ∈ N → S'.coord t₀ p = S.chartLagrangian x t₀ p) :
    eulerLagrange S' t₀ (fun σ : ℝ ↦ extChartAt I x (γ (σ +ᵥ t₀))) τ₀ = 0 := by
  set O : Set ℝ := Ioo 0 (t₁ -ᵥ t₀) ∩ (fun σ : ℝ ↦ γ (σ +ᵥ t₀)) ⁻¹' (extChartAt I x).source
  have hOo : IsOpen O := isOpen_Ioo.inter ((isOpen_extChartAt_source x).preimage
    (hc.1.continuous.comp (Time.contMDiff_vadd t₀ ∞).continuous))
  have hqO := fun σ (hσ : σ ∈ O) ↦ Time.contDiffAt_extChartAt_comp_vadd x t₀ (hc.1 _) hσ.2
  obtain ⟨d, hd, hCO⟩ : ∃ d > 0, Icc (τ₀ - d) (τ₀ + d) ⊆ O := by
    simpa [Real.closedBall_eq_Icc] using Metric.nhds_basis_closedBall.mem_iff.1
      (hOo.mem_nhds ⟨hτ, hx⟩)
  obtain ⟨q', hq', hq'q⟩ := exists_contDiff_eventuallyEq hOo hqO isCompact_Icc hCO
  have hKt : q' '' Icc (τ₀ - d) (τ₀ + d) ⊆ (extChartAt I x).target := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (hq'q σ hσ).eq_of_nhds ▸ (extChartAt I x).map_source (hCO hσ).2
  obtain ⟨S'', N'', hNo'', hKN, hNt, hS''⟩ :=
    S.exists_lagrangianSystem_coord_eq x t₀ (isCompact_Icc.image hq'.continuous) hKt
  have hτ₀K : τ₀ ∈ Icc (τ₀ - d) (τ₀ + d) := ⟨by linarith, by linarith⟩
  have hT := (hτ.1.trans hτ.2).le
  have hsub : Ioc (τ₀ - d) (τ₀ + d) ⊆ Ioc 0 (t₁ -ᵥ t₀) := fun σ hσ ↦
    Ioo_subset_Ioc_self (hCO ⟨hσ.1.le, hσ.2⟩).1
  have hzero := eqOn_Icc_zero_of_integral_contDiff_smul_eq_zero
    (contDiff_eulerLagrange hq').continuous.continuousOn (by linarith : τ₀ - d < τ₀ + d)
    fun ψ hψ hψs w ↦ by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub
          fun σ hσ ↦ ?_,
        ← intervalIntegral.integral_of_le hT]
      · exact integral_eulerLagrange_eq_zero_of_isCriticalPoint_chart S x hc hT hNo'' hNt hS'' hq'
          isCompact_Icc (fun τ hτ ↦ (hCO hτ).2) hq'q (fun τ hτ ↦ hKN ⟨τ, hτ, rfl⟩) hψ
          (hψs.trans fun σ hσ ↦ (hCO (Ioo_subset_Icc_self hσ)).1)
          (hψs.trans Ioo_subset_Icc_self) w
      · have : ψ σ = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hσ.2 (Ioo_subset_Ioc_self (hψs h))
        simp [this]
  rw [← eulerLagrange_congr (hq'q τ₀ hτ₀K),
    eulerLagrange_congr_lagrangian (hNo.inter hNo'')
      (hq'.continuous.continuousAt.eventually_mem ((hNo.inter hNo'').mem_nhds
        ⟨(hq'q τ₀ hτ₀K).eq_of_nhds ▸ hqN, hKN ⟨τ₀, hτ₀K, rfl⟩⟩))
      fun p hp ↦ (hS' p hp.1).trans (hS'' p hp.2).symm]
  exact hzero τ₀ hτ₀K

omit [BoundarylessManifold I M] in
/-- `eulerLagrange_eq_zero_of_isCriticalPoint_chart` with the system `S'` on the coordinate space
`E` constructed. -/
lemma exists_eulerLagrange_eq_zero_of_isCriticalPoint_chart [I.Boundaryless]
    [FiniteDimensional ℝ E] (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}
    (hc : S.IsCriticalPoint γ t₀ t₁) (x : M) {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo 0 (t₁ -ᵥ t₀))
    (hx : γ (τ₀ +ᵥ t₀) ∈ (extChartAt I x).source) :
    ∃ (S' : LagrangianSystem 𝓘(ℝ, E) E) (N : Set E), IsOpen N ∧
      extChartAt I x (γ (τ₀ +ᵥ t₀)) ∈ N ∧
      (∀ p : ℝ × E × E, p.2.1 ∈ N → S'.coord t₀ p = S.chartLagrangian x t₀ p) ∧
      eulerLagrange S' t₀ (fun σ : ℝ ↦ extChartAt I x (γ (σ +ᵥ t₀))) τ₀ = 0 := by
  obtain ⟨S', N, hNo, hKN, -, hS'⟩ := S.exists_lagrangianSystem_coord_eq x t₀
    isCompact_singleton (Set.singleton_subset_iff.2 ((extChartAt I x).map_source hx))
  have hqN := hKN (Set.mem_singleton _)
  exact ⟨S', N, hNo, hqN, hS', S.eulerLagrange_eq_zero_of_isCriticalPoint_chart hc x hτ hx S' hNo
    hqN hS'⟩

end LagrangianSystem

end ClassicalMechanics
