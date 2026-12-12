/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.CurveLift
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.ContMDiff.Atlas
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.ContMDiff.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart

/-!

# Variations of a curve with fixed endpoints

Two-parameter families of curves that keep the endpoints of a central curve fixed.

## i. Overview

A variation of a curve `γ : ℝ → M` is a two-parameter family `F : ℝ → ℝ → M` with `F 0 = γ`. Its
first argument is the variation parameter `s` and its second argument the curve parameter `t`. A
`C^n` variation with fixed endpoints between `a` and `b` is `C^n` along `{0} × [a, b]`. For `s` near
`0` its curves start at `γ a` and end at `γ b`. These are the variations of Hamilton's principle of
stationary action.

A chart variation pushes a curve in the direction of a coordinate vector `e` of the extended chart
`ψ` at a point `x₀`. At the times of a set `J` it is `(s, t) ↦ ψ⁻¹ (ψ (γ t) + (s φ(t)) • e)` for a
profile `φ`. Outside `J` it is the curve itself. On a `C^n` manifold without boundary a `C^n`
profile supported in an open subset of the interval between `a` and `b` gives a `C^n` variation
with fixed endpoints. These are the test variations of Hamilton's principle in a chart.

## ii. Key results

- `Manifold.IsFixedEndpointVariation` : a `C^n` variation with fixed endpoints.
- `Manifold.IsFixedEndpointVariation.of_le` : a `C^n` variation with fixed endpoints is a `C^m`
  one for every `m ≤ n`.
- `Manifold.chartVariation` : the variation of a curve in the direction of a coordinate vector of
  an extended chart.
- `Manifold.contMDiffAt_chartVariation` : the chart variation of a `C^n` curve with a `C^n`
  profile is `C^n`.
- `Manifold.extChartAt_tangent_curveVelocityLift_chartVariation` : the velocity of a chart
  variation read in a tangent-bundle chart.
- `Manifold.isFixedEndpointVariation_chartVariation` : a chart variation with a profile supported
  inside the interval is a variation with fixed endpoints.

## iii. Table of contents

- A. Variations of a curve with fixed endpoints
- B. Variations in a chart

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.Variation`.
- Section B is adapted from the Tau Ceti library,
  `TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation`.

-/

/-! ## A. Variations of a curve with fixed endpoints -/

public section

open Filter Set
open scoped Manifold Topology

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {m n : WithTop ℕ∞} {F : ℝ → ℝ → M} {a b : ℝ}

variable (I) in
/-- A two-parameter family `F : ℝ → ℝ → M` is a `C^n` variation with fixed endpoints of its
central curve `F 0` between the parameters `a` and `b` when the uncurried family
`(s, t) ↦ F s t` is `C^n` at every point of `{0} × [a, b]` and, for `s` near `0`, the curve `F s`
passes through `F 0 a` at `a` and through `F 0 b` at `b`. -/
structure IsFixedEndpointVariation (n : WithTop ℕ∞) (F : ℝ → ℝ → M) (a b : ℝ) : Prop where
  /-- A fixed-endpoint variation is `C^n` at every point of `{0} × [a, b]`. -/
  contMDiffAt : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)
  /-- Near `s = 0`, the curves of a fixed-endpoint variation start at `F 0 a`. -/
  eventually_apply_left : ∀ᶠ s in 𝓝 0, F s a = F 0 a
  /-- Near `s = 0`, the curves of a fixed-endpoint variation end at `F 0 b`. -/
  eventually_apply_right : ∀ᶠ s in 𝓝 0, F s b = F 0 b

namespace IsFixedEndpointVariation

/-- A `C^n` fixed-endpoint variation is a `C^m` fixed-endpoint variation for every `m ≤ n`. -/
theorem of_le (h : IsFixedEndpointVariation I n F a b) (hmn : m ≤ n) :
    IsFixedEndpointVariation I m F a b :=
  ⟨fun t ht ↦ (h.contMDiffAt t ht).of_le hmn, h.eventually_apply_left, h.eventually_apply_right⟩

end IsFixedEndpointVariation

end Manifold

/-!

## B. Variations in a chart

-/

noncomputable section

open scoped ContDiff Manifold Topology

section

open Bundle Filter Metric Set

open scoped ContDiff Manifold Topology

section

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞} {γ : ℝ → M} {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E}

/-- Near an interior parameter, a curve continuous there and passing through the source of an
extended chart stays in that source throughout some closed parameter ball contained in the interval
interior. -/
theorem exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ uIoo a b) (hγ : ContinuousAt γ t₀)
    (hsrc : γ t₀ ∈ (extChartAt I x₀).source) :
    ∃ δ > 0, closedBall t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I x₀).source := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds ht₀)
    (hγ.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) x₀).mem_nhds hsrc)))
  exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hsub⟩

open scoped Classical in
variable (I) in
/-- The variation of `γ` which, at the parameters of `J`, pushes `γ t` in the direction of the
coordinate vector `e` of the extended chart at `x₀`, with profile `φ`:
`(s, t) ↦ ψ⁻¹ (ψ (γ t) + (s φ(t)) • e)` for `ψ = extChartAt I x₀`.  Outside `J` it is `γ`. -/
def chartVariation (γ : ℝ → M) (x₀ : M) (J : Set ℝ) (φ : ℝ → ℝ) (e : E) (s t : ℝ) : M :=
  if t ∈ J then (extChartAt I x₀).symm (extChartAt I x₀ (γ t) + (s * φ t) • e) else γ t

/-- At a parameter of `J`, the chart variation is given by the chart formula. -/
theorem chartVariation_of_mem {t : ℝ} (ht : t ∈ J) (s : ℝ) :
    chartVariation I γ x₀ J φ e s t =
      (extChartAt I x₀).symm (extChartAt I x₀ (γ t) + (s * φ t) • e) := by
  simp [chartVariation, ht]

/-- Outside `J`, the chart variation is `γ`. -/
@[simp]
theorem chartVariation_of_notMem {t : ℝ} (ht : t ∉ J) (s : ℝ) :
    chartVariation I γ x₀ J φ e s t = γ t := by
  simp [chartVariation, ht]

/-- Where the displacement `s φ(t)` vanishes, the chart variation is `γ`. -/
theorem chartVariation_of_mul_eq_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    {s t : ℝ} (h : s * φ t = 0) : chartVariation I γ x₀ J φ e s t = γ t := by
  by_cases htJ : t ∈ J
  · rw [chartVariation_of_mem htJ, h, zero_smul, add_zero]
    exact (extChartAt I x₀).left_inv (hJ t htJ)
  · exact chartVariation_of_notMem htJ s

/-- The central curve of the chart variation is `γ`. -/
theorem chartVariation_zero (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) :
    chartVariation I γ x₀ J φ e 0 = γ :=
  funext fun _ ↦ chartVariation_of_mul_eq_zero hJ (zero_mul _)

/-- Away from the support of its profile, a chart variation has the velocity of the central
curve. -/
theorem curveVelocityLift_chartVariation_of_notMem_tsupport
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) {s t : ℝ} (ht : t ∉ tsupport φ) :
    curveVelocityLift I (chartVariation I γ x₀ J φ e s) t = curveVelocityLift I γ t := by
  have hev : chartVariation I γ x₀ J φ e s =ᶠ[𝓝 t] γ :=
    (notMem_tsupport_iff_eventuallyEq.mp ht).mono fun r hr ↦
      chartVariation_of_mul_eq_zero hJ (by rw [hr, Pi.zero_apply, mul_zero])
  rw [← curveVelocityLiftWithin_univ, ← curveVelocityLiftWithin_univ]
  exact Filter.EventuallyEq.curveVelocityLiftWithin_eq (by rwa [nhdsWithin_univ]) hev.self_of_nhds

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, if a curve `γ` stays in the source of the extended chart `ψ`
at `x₀` along a compact set `K` of times, along which `ψ ∘ γ` is continuous, then for `s` near `0`
the displaced points `ψ (γ t) + (s φ(t)) • e` of a continuous profile `φ` stay in the chart target
along `K`. -/
theorem eventually_forall_add_smul_mem_extChartAt_target {K : Set ℝ} (hK : IsCompact K)
    (hq : ∀ t ∈ K, ContinuousAt (extChartAt I x₀ ∘ γ) t)
    (hsrc : ∀ t ∈ K, γ t ∈ (extChartAt I x₀).source) (hφ : Continuous φ) (e : E) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, extChartAt I x₀ (γ t) + (s * φ t) • e ∈ (extChartAt I x₀).target :=
  hK.eventually_forall_of_forall_eventually fun t ht ↦ by
    have hcont :
        ContinuousAt (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2) + (z.1 * φ z.2) • e) (0, t) :=
      (ContinuousAt.comp (x := (0, t)) (hq t ht) continuousAt_snd).add
        ((continuousAt_fst.mul (hφ.continuousAt.comp continuousAt_snd)).smul continuousAt_const)
    refine hcont.preimage_mem_nhds ((isOpen_extChartAt_target (I := I) x₀).mem_nhds ?_)
    simp only [zero_mul, zero_smul, add_zero]
    exact (extChartAt I x₀).map_source (hsrc t ht)

/-- On a `C^n` manifold without boundary, the chart variation of a curve which is `C^n` at `t`,
for a `C^n` profile supported in the open set `J`, is `C^n` at `(s, t)` provided that, if `t ∈ J`,
the displaced point `ψ (γ t) + (s φ(t)) • e` lies in the chart target. -/
theorem contMDiffAt_chartVariation [IsManifold I n M] (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J)
    {s t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hT : t ∈ J → extChartAt I x₀ (γ t) + (s * φ t) • e ∈ (extChartAt I x₀).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ chartVariation I γ x₀ J φ e z.1 z.2) (s, t) := by
  by_cases htJ : t ∈ J
  · -- near `(s, t)` the family is given by the chart formula
    have hc : ContDiffAt ℝ n (extChartAt I x₀ ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_extChartAt' (by simpa using hJ t htJ)).comp t hγ)
    have hg : ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ extChartAt I x₀ (γ z.2) + (z.1 * φ z.2) • e)
        (s, t) :=
      (hc.comp (s, t) contDiffAt_snd).add
        ((contDiffAt_fst.mul (hφ.contDiffAt.comp (s, t) contDiffAt_snd)).smul contDiffAt_const)
    have hmem := hT htJ
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x₀).symm
        (extChartAt I x₀ (γ t) + (s * φ t) • e) :=
      (contMDiffOn_extChartAt_symm x₀ _ hmem).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hmem)
    refine (hsymm.comp (s, t) (contMDiffAt_iff_contDiffAt.mpr hg)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hJo.mem_nhds htJ)] with z hz
    exact chartVariation_of_mem hz z.1
  · -- away from the support of `φ` the family is `γ`, which is `C^n` near `t`
    have hev : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ htJ (hφJ h)
    refine (hγ.comp (s, t) contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hev] with z hz
    exact chartVariation_of_mul_eq_zero hJ (by rw [hz, Pi.zero_apply, mul_zero])

variable [IsManifold I 1 M]

/-- The velocity of a chart variation in a tangent-bundle chart. At a time `t` where the
displaced point `ψ (γ t) + (s φ(t)) • e` lies in the target of the extended chart `ψ` at `w₀.proj`,
the velocity of the chart variation `F s` has, in the tangent-bundle chart at `w₀`, the
coordinates of the displaced chart curve `r ↦ ψ (γ r) + (s φ(r)) • e` and of its velocity. -/
theorem extChartAt_tangent_curveVelocityLift_chartVariation {w₀ : TangentBundle I M}
    (hJo : IsOpen J) (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I w₀.proj).source) (hφ : ContDiff ℝ 1 φ)
    (hφJ : tsupport φ ⊆ J) {s t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hsrc : γ t ∈ (extChartAt I w₀.proj).source)
    (hT : extChartAt I w₀.proj (γ t) + (s * φ t) • e ∈ (extChartAt I w₀.proj).target) :
    extChartAt I.tangent w₀ (curveVelocityLift I (chartVariation I γ w₀.proj J φ e s) t) =
      (extChartAt I w₀.proj (γ t) + (s * φ t) • e,
        deriv (fun r ↦ extChartAt I w₀.proj (γ r) + (s * φ r) • e) t) := by
  set ψ := extChartAt I w₀.proj
  set Q : ℝ → E := fun r ↦ ψ (γ r) + (s * φ r) • e with hQ
  have hqd : DifferentiableAt ℝ (ψ ∘ γ) t :=
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp t hγ).differentiableAt
  have hQd : DifferentiableAt ℝ Q t :=
    hqd.add (((differentiableAt_const _).mul (hφ.differentiable one_ne_zero t)).smul_const e)
  by_cases htφ : t ∈ tsupport φ
  · -- Near `t` the curve `F s` is `ψ⁻¹ ∘ Q`, and `ψ ∘ ψ⁻¹ ∘ Q` is `Q`.
    have hFc : chartVariation I γ w₀.proj J φ e s =ᶠ[𝓝 t] ψ.symm ∘ Q :=
      eventually_of_mem (hJo.mem_nhds (hφJ htφ)) fun r hr ↦ chartVariation_of_mem hr s
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (ψ.symm ∘ Q) t :=
      ((mdifferentiableWithinAt_extChartAt_symm hT).mdifferentiableAt
        (by rw [I.range_eq_univ]; exact univ_mem)).comp t hQd.mdifferentiableAt
    have hψc : ψ ∘ (ψ.symm ∘ Q) =ᶠ[𝓝 t] Q :=
      eventually_of_mem (hQd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target (I := I) w₀.proj).mem_nhds hT)) fun r hr ↦ ψ.right_inv hr
    rw [← curveVelocityLiftWithin_univ, Filter.EventuallyEq.curveVelocityLiftWithin_eq
      (by rwa [nhdsWithin_univ]) hFc.self_of_nhds, curveVelocityLiftWithin_univ,
      extChartAt_tangent_curveVelocityLift hcd w₀ (ψ.map_target hT), hψc.deriv_eq]
    exact Prod.ext (ψ.right_inv hT) rfl
  · -- Near `t` the curve `F s` is `γ` and the displaced chart curve is `ψ ∘ γ`.
    have hQq : Q =ᶠ[𝓝 t] ψ ∘ γ := (notMem_tsupport_iff_eventuallyEq.mp htφ).mono fun r hr ↦ by
      simp [hQ, hr]
    rw [curveVelocityLift_chartVariation_of_notMem_tsupport hJ htφ,
      extChartAt_tangent_curveVelocityLift hγ w₀ hsrc, hQq.deriv_eq]
    exact Prod.ext (by rw [image_eq_zero_of_notMem_tsupport htφ, mul_zero, zero_smul, add_zero])
      rfl

omit [IsManifold I 1 M] in
/-- On a `C^n` manifold, the chart variation of a curve which is `C^n` on `[a, b]`, for a `C^n`
profile supported in an open set `J ⊆ uIoo a b`, is a `C^n` variation with fixed endpoints between
`a` and `b`. -/
theorem isFixedEndpointVariation_chartVariation {a b : ℝ} [IsManifold I n M] (hJo : IsOpen J)
    (hJab : J ⊆ uIoo a b) (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ)
    (hφJ : tsupport φ ⊆ J) (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsFixedEndpointVariation I n (chartVariation I γ x₀ J φ e) a b := by
  have hend : ∀ c ∉ uIoo a b, ∀ᶠ s in 𝓝 (0 : ℝ),
      chartVariation I γ x₀ J φ e s c = chartVariation I γ x₀ J φ e 0 c :=
    fun c hc ↦ .of_forall fun s ↦ by
      rw [chartVariation_of_notMem (fun hcJ ↦ hc (hJab hcJ)),
        chartVariation_of_notMem (fun hcJ ↦ hc (hJab hcJ))]
  exact ⟨fun t ht ↦ contMDiffAt_chartVariation hJo hJ hφ hφJ (hγ t ht)
      fun htJ ↦ by simpa using (extChartAt I x₀).map_source (hJ t htJ),
    hend a left_notMem_uIoo, hend b right_notMem_uIoo⟩

end Boundaryless

end Manifold

end

end

end
