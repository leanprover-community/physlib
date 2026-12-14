/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Regular
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent

/-!

# Motions of a Lagrangian system

A motion of a Lagrangian system is a trajectory whose states of motion obey Lagrange's equation.

## i. Overview

A trajectory `γ : Time → Q` is a motion of the Lagrangian `L` when its states of motion
`t ↦ (γ t, γ̇ t)` obey Lagrange's equation `ω_L(γ̈, ·) = dE` at every instant, where `γ̈` is the
rate of change of the state of motion. The energy is conserved along every motion:
`dE(γ̈) = ω_L(γ̈, γ̈) = 0`. No regularity of `L` is needed for this.

In a chart with positions `q` and velocities `v`, Lagrange's equation of a regular Lagrangian is
the pair of Euler–Lagrange equations `q̇ = v` and `d/dt ∂L/∂v = ∂L/∂q`. They hold in one chart
exactly when they hold in any other. A trajectory of a regular Lagrangian is a motion exactly
when it solves the Euler–Lagrange equations in every chart.

## ii. Key results

- `Lagrangian.IsMotion` : A motion of a Lagrangian system.
- `Lagrangian.IsMotion.energy_eq` : The energy is conserved along a motion.
- `Lagrangian.EulerLagrangeAt` : The Euler–Lagrange equations in a chart.
- `Lagrangian.eulerLagrangeAt_iff_of_mem_source` : The Euler–Lagrange equations do not depend on
  the chart.
- `Lagrangian.IsRegular.isMotion_iff_eulerLagrangeAt` : A trajectory is a motion exactly when it
  solves the Euler–Lagrange equations in every chart.
- `Lagrangian.IsRegular.isMotion_iff_hasMFDerivAt_vectorField` : The motions are the trajectories
  whose states of motion are integral curves of the Lagrangian vector field.

## iii. Table of contents

- A. Motions
- B. Conservation of energy
- C. The Euler–Lagrange equations in a chart
- D. Motions solve the Euler–Lagrange equations
- E. Motions as integral curves

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.5, in
  particular Proposition 3.5.17 [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  sections 7.3 and 7.4, in particular Proposition 7.3.1 [ref: MarsdenRatiu1999].
- The proofs of sections C and D are adapted from the Tau Ceti library,
  `TauCeti.Geometry.Symplectic.Cotangent.Bundle.LagrangianVectorField`.

-/

@[expose] public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

namespace Lagrangian

variable (L : Lagrangian I Q)

/-!

## A. Motions

-/

/-- A trajectory `γ` is a motion of the Lagrangian `L` when its state of motion changes
differentiably in time and its rate of change `γ̈` obeys Lagrange's equation `ω_L(γ̈, ·) = dE` at
every instant. -/
def IsMotion (γ : Time → Q) : Prop :=
  ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t ∧
    ∀ w, SmoothBundleForm.eval₂ L.lagrangeForm (velocity I γ t)
      (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ)) w =
      mvfderiv I.tangent L.energy (velocity I γ t) w

/-!

## B. Conservation of energy

-/

variable {L}

/-- Conservation of energy: the energy of a Lagrangian system is the same at all times along a
motion. -/
theorem IsMotion.energy_eq {γ : Time → Q} (h : L.IsMotion γ) (t₁ t₂ : Time) :
    L.energy (velocity I γ t₁) = L.energy (velocity I γ t₂) := by
  refine Time.eq_of_hasMFDerivAt_zero (f := L.energy ∘ velocity I γ) (fun t ↦ ?_) t₁ t₂
  have hE := ((L.contMDiff_energy (velocity I γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  convert hE.comp t (h t).1.hasMFDerivAt using 1
  refine ContinuousLinearMap.ext_ring ?_
  -- `dE(γ̈) = ω_L(γ̈, γ̈)`, which vanishes because `ω_L` is alternating.
  change 0 = mvfderiv I.tangent L.energy (velocity I γ t)
    (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ))
  rw [← (h t).2, ← SmoothForm.bilinFormAt_apply]
  exact (SmoothForm.isAlt_bilinFormAt L.lagrangeForm _ _).symm

/-!

## C. The Euler–Lagrange equations in a chart

-/

variable (L)

/-- The Euler–Lagrange equations at time `s` for a curve `c` of states of motion, read in the
tangent-bundle chart at `w₀`. In the coordinates `(q, v)` of the chart the position changes with
the velocity, `q' = v`, and the momentum changes by the generalized force,
`d/ds ∂ℓ/∂v = ∂ℓ/∂q`, where `ℓ = L ∘ (chart at w₀)⁻¹` is the Lagrangian in coordinates. -/
def EulerLagrangeAt (w₀ : TangentBundle I Q) (c : ℝ → TangentBundle I Q) (s : ℝ) : Prop :=
  HasDerivAt (fun r ↦ (extChartAt I.tangent w₀ (c r)).1) (extChartAt I.tangent w₀ (c s)).2 s ∧
    HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (c r)).1, u))) (extChartAt I.tangent w₀ (c r)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (c s)).2))) (extChartAt I.tangent w₀ (c s)).1) s

variable [I.Boundaryless]

/-- The Euler–Lagrange equations pass from the tangent-bundle chart at `w₀` to the one at `w₁`
along the change of coordinates. -/
lemma EulerLagrangeAt.of_mem_source {c : ℝ → TangentBundle I Q} {s : ℝ} {w₀ w₁ : TangentBundle I Q}
    (hEuler : L.EulerLagrangeAt w₀ c s) (hc : ContinuousAt c s)
    (h₀ : c s ∈ (extChartAt I.tangent w₀).source) (h₁ : c s ∈ (extChartAt I.tangent w₁).source) :
    L.EulerLagrangeAt w₁ c s := by
  obtain ⟨hq, hEuler⟩ := hEuler
  set Ψ := extChartAt I.tangent w₀
  set Φ := extChartAt I.tangent w₁
  -- The changes of base charts between the two tangent charts, in both directions.
  set φ := extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm
  set ψ := extChartAt I w₀.proj ∘ (extChartAt I w₁.proj).symm
  have hev : ∀ᶠ r in 𝓝 s, c r ∈ Ψ.source ∧ c r ∈ Φ.source :=
    hc.eventually
      (Filter.inter_mem (extChartAt_source_mem_nhds' h₀) (extChartAt_source_mem_nhds' h₁))
  have hΦ : ∀ᶠ r in 𝓝 s, Φ (c r) = (φ (Ψ (c r)).1, fderiv ℝ φ (Ψ (c r)).1 (Ψ (c r)).2) :=
    hev.mono fun r hr ↦ Manifold.extChartAt_tangent_eq_fderiv hr.1 hr.2
  have hΨ : ∀ᶠ r in 𝓝 s, Ψ (c r) = (ψ (Φ (c r)).1, fderiv ℝ ψ (Φ (c r)).1 (Φ (c r)).2) :=
    hev.mono fun r hr ↦ Manifold.extChartAt_tangent_eq_fderiv hr.2 hr.1
  have hbase₀ : (c s).proj ∈ (extChartAt I w₀.proj).source :=
    ((Bundle.mem_extChartAt_source_iff w₀ (c s)).1 h₀).2
  have hbase₁ : (c s).proj ∈ (extChartAt I w₁.proj).source :=
    ((Bundle.mem_extChartAt_source_iff w₁ (c s)).1 h₁).2
  -- Both changes of base charts are smooth at the relevant points.
  have hψ : ContDiffAt ℝ ∞ ψ (Φ (c s)).1 :=
    contDiffAt_ext_coord_change _ _ (PartialEquiv.mem_symm_trans_source _ hbase₁ hbase₀)
  have hφ : ContDiffAt ℝ ∞ φ (Ψ (c s)).1 :=
    contDiffAt_ext_coord_change _ _ (PartialEquiv.mem_symm_trans_source _ hbase₀ hbase₁)
  -- The position in the chart at `w₁` has velocity the velocity coordinate there.
  have hq₁ : HasDerivAt (fun r ↦ (Φ (c r)).1) (Φ (c s)).2 s := by
    have h := (hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s hq rfl
    rw [hΦ.self_of_nhds]
    exact h.congr_of_eventuallyEq (hΦ.mono fun r hr ↦ congrArg Prod.fst hr)
  refine ⟨hq₁, ?_⟩
  -- The Lagrangians in the coordinates of the two charts are related by the tangent map of `ψ`.
  refine eulerLagrange_of_comp (L := fun _ ↦ L ∘ Φ.symm) (L' := fun _ ↦ L ∘ Ψ.symm) hq₁
    (hψ.of_le (by norm_num)) ?_ ?_ ?_
  · filter_upwards [hev] with r hr
    exact (Manifold.extChartAt_tangent_symm_eventuallyEq hr.2 hr.1).fun_comp L
  · filter_upwards [hev, hΨ] with r hr hr'
    rw [← hr']
    exact ((L.contDiffOn_comp_extChartAt_symm w₀).contDiffAt
      ((isOpen_extChartAt_target w₀).mem_nhds (Ψ.map_source hr.1))).differentiableAt (by simp)
  · have hEq : (fun r ↦ fderiv ℝ (fun u ↦ (L ∘ Ψ.symm) (ψ (Φ (c r)).1, u))
        (fderiv ℝ ψ (Φ (c r)).1 (Φ (c r)).2)) =ᶠ[𝓝 s]
        fun r ↦ fderiv ℝ (fun u ↦ L (Ψ.symm ((Ψ (c r)).1, u))) (Ψ (c r)).2 :=
      hΨ.mono fun r hr ↦ by simp only [hr, Function.comp_apply]
    have hs' := hΨ.self_of_nhds
    rw [Prod.ext_iff] at hs'
    simp only [hs'.1, hs'.2] at hEuler
    exact hEuler.congr_of_eventuallyEq hEq

/-- The Euler–Lagrange equations do not depend on the chart: for a curve of states of motion
continuous at `s`, they hold at `s` in the tangent-bundle chart at `w₀` exactly when they hold in
the one at `w₁`. -/
lemma eulerLagrangeAt_iff_of_mem_source {c : ℝ → TangentBundle I Q} {s : ℝ}
    (hc : ContinuousAt c s) {w₀ w₁ : TangentBundle I Q}
    (h₀ : c s ∈ (extChartAt I.tangent w₀).source) (h₁ : c s ∈ (extChartAt I.tangent w₁).source) :
    L.EulerLagrangeAt w₀ c s ↔ L.EulerLagrangeAt w₁ c s :=
  ⟨fun h ↦ h.of_mem_source L hc h₀ h₁, fun h ↦ h.of_mem_source L hc h₁ h₀⟩

/-- A curve of states of motion whose rate of change `X` at `s` obeys Lagrange's equation
`ω_L(X, ·) = dE` solves the Euler–Lagrange equations at `s` in every chart around `c s`, where the
fibre Hessian is injective. -/
lemma eulerLagrangeAt_of_hasMFDerivAt {c : ℝ → TangentBundle I Q} {s : ℝ}
    (hv : Function.Injective (L.fiberHessian (c s))) {X : TangentSpace I.tangent (c s)}
    (hX : ∀ W, SmoothBundleForm.eval₂ L.lagrangeForm (c s) X W =
      mvfderiv I.tangent L.energy (c s) W)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent c s ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (w₀ : TangentBundle I Q) (h₀ : c s ∈ (extChartAt I.tangent w₀).source) :
    L.EulerLagrangeAt w₀ c s := by
  refine (L.eulerLagrangeAt_iff_of_mem_source hc.continuousAt (mem_extChartAt_source _) h₀).1 ?_
  set Φ := extChartAt I.tangent (c s)
  have hchart : HasDerivAt (fun r ↦ ((Φ (c r)).1, (Φ (c r)).2)) X s :=
    Manifold.hasDerivAt_extChartAt_comp_curve hc
  -- The position part of `X` is the velocity of `c s`, which is its own velocity coordinate.
  have hX₁ : X.1 = (Φ (c s)).2 := by
    have h := L.mfderiv_proj_eq_snd_of_eval₂_lagrangeForm hv hX
    rw [Bundle.mfderiv_proj] at h
    rw [Manifold.extChartAt_tangent_self_snd, ← h]
    rfl
  exact eulerLagrange_of_hasDerivAt_of_symplecticForm (L := L ∘ Φ.symm)
    (((L.contMDiff (c s)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hX₁ fun W ↦
    (L.eval₂_lagrangeForm_eq_fderiv_linearLegendreMap (c s) _ W).symm.trans
      ((hX W).trans (DFunLike.congr_fun (L.mvfderiv_energy_eq_fderiv (c s)) W))

/-- A curve of states of motion with rate of change `X` at `s` which solves the Euler–Lagrange
equations at `s` in some chart around `c s` obeys Lagrange's equation `ω_L(X, ·) = dE` at `s`. No
regularity of `L` is needed. -/
lemma eval₂_lagrangeForm_eq_of_eulerLagrangeAt {c : ℝ → TangentBundle I Q} {s : ℝ}
    {X : TangentSpace I.tangent (c s)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent c s ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    {w₀ : TangentBundle I Q} (h₀ : c s ∈ (extChartAt I.tangent w₀).source)
    (hEuler : L.EulerLagrangeAt w₀ c s) (W : TangentSpace I.tangent (c s)) :
    SmoothBundleForm.eval₂ L.lagrangeForm (c s) X W = mvfderiv I.tangent L.energy (c s) W := by
  obtain ⟨hq, hEuler⟩ := hEuler.of_mem_source L hc.continuousAt h₀ (mem_extChartAt_source _)
  set Φ := extChartAt I.tangent (c s)
  have hchart : HasDerivAt (fun r ↦ ((Φ (c r)).1, (Φ (c r)).2)) X s :=
    Manifold.hasDerivAt_extChartAt_comp_curve hc
  -- In the chart at `c s`, `ω_L` and `dE` are those of the Lagrangian `L ∘ Φ⁻¹` in coordinates.
  rw [L.eval₂_lagrangeForm_eq_fderiv_linearLegendreMap (c s) X W,
    L.mvfderiv_energy_eq_fderiv (c s)]
  exact (symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange (L := L ∘ Φ.symm)
    (((L.contMDiff (c s)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hq
      hEuler).2 W

/-!

## D. Motions solve the Euler–Lagrange equations

-/

variable {L}

/-- A trajectory with differentiable states of motion is a motion of a regular Lagrangian exactly
when at every instant `t` it solves the Euler–Lagrange equations in every chart around its state of
motion, in the time `τ` measured from `t`. -/
theorem IsRegular.isMotion_iff_eulerLagrangeAt (hL : L.IsRegular) {γ : Time → Q}
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t) :
    L.IsMotion γ ↔ ∀ t (w₀ : TangentBundle I Q),
      velocity I γ t ∈ (extChartAt I.tangent w₀).source →
        L.EulerLagrangeAt w₀ (fun τ ↦ velocity I γ (τ +ᵥ t)) 0 := by
  -- Read the instant `t` as the time `0` measured from `t`.
  have e : ∀ t, velocity I γ ((0 : ℝ) +ᵥ t) = velocity I γ t := fun t ↦ by rw [zero_vadd]
  refine ⟨fun h t w₀ h₀ ↦ ?_, fun h t ↦ ⟨hγ t, fun W ↦ ?_⟩⟩
  · refine L.eulerLagrangeAt_of_hasMFDerivAt (hL _).injective ?_
      (hasMFDerivAt_velocity_comp_vadd (hγ t)) w₀ (by rw [e]; exact h₀)
    rw [e]
    exact (h t).2
  · have hW := L.eval₂_lagrangeForm_eq_of_eulerLagrangeAt (hasMFDerivAt_velocity_comp_vadd (hγ t))
      (by rw [e]; exact mem_extChartAt_source _) (h t _ (mem_extChartAt_source _)) W
    rw [e] at hW
    exact hW

/-!

## E. Motions as integral curves

-/

/-- On a finite-dimensional configuration manifold the motions of a regular Lagrangian are the
trajectories whose states of motion form integral curves of the Lagrangian vector field `X_E`. -/
lemma IsRegular.isMotion_iff_hasMFDerivAt_vectorField [FiniteDimensional ℝ E]
    (hL : L.IsRegular) {γ : Time → Q} :
    L.IsMotion γ ↔ ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (L.vectorField (velocity I γ t))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun h t ↦ ?_, fun h t ↦ ⟨(h t).mdifferentiableAt, fun w ↦ ?_⟩⟩
  · have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ)) :
        ℝ →L[ℝ] TangentSpace I.tangent (velocity I γ t)) =
        mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t :=
      ContinuousLinearMap.ext_ring (one_smul ℝ _)
    rw [← hL.eq_vectorField (h t).2]
    exact (congrArg (HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t) e).mpr (h t).1.hasMFDerivAt
  · have hγ : mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ) =
        L.vectorField (velocity I γ t) := by
      rw [(h t).mfderiv]
      exact one_smul ℝ _
    rw [hγ]
    exact SmoothTwoForm.isHamiltonianVectorField_iff.1 hL.isLagrangianVectorField_vectorField _ w

end Lagrangian

end ClassicalMechanics.Geometric
