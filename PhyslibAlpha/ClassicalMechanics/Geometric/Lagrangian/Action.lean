/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Motion
public import PhyslibAlpha.Mathematics.Geometry.Manifold.LagrangianAction

/-!

# Hamilton's principle

The motions of a regular Lagrangian are the trajectories along which the action is stationary.

## i. Overview

The action of a Lagrangian `L` along a trajectory `γ : Time → Q` from the instant `t₁` to the
instant `t₂` is the integral `∫ L(γ̇)` of `L` over the states of motion of `γ` between them. A
trajectory is a stationary point of the action when every variation of it which keeps its
positions at `t₁` and `t₂` fixed leaves the action unchanged to first order. Variations are read in
the time measured from `t₁`, as families `F : ℝ → ℝ → Q` of curves of time coordinates.

Hamilton's principle says that a smooth trajectory is a motion of a regular Lagrangian exactly when
the action is stationary along it between any two instants. The proof reads both conditions in
charts: stationarity of the action is equivalent to the Euler–Lagrange equations in every chart at
every time strictly between `t₁` and `t₂`, and so is Lagrange's equation `ω_L(γ̈, ·) = dE`.

## ii. Key results

- `Lagrangian.action` : The action of a Lagrangian along a trajectory.
- `Lagrangian.IsActionStationary` : A trajectory is a stationary point of the action.
- `Lagrangian.eulerLagrangeAt_curveVelocityLift_iff` : The Euler–Lagrange equations of the states
  of motion of a curve, in the coordinates of the curve.
- `Lagrangian.IsRegular.isMotion_iff_forall_isActionStationary` : Hamilton's principle.

## iii. Table of contents

- A. The action
- B. The Euler–Lagrange equations of a curve in coordinates
- C. Hamilton's principle

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, Theorem 3.8.3
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  Theorem 8.1.3 [ref: MarsdenRatiu1999].
- The action of a Lagrangian on a manifold and its stationary points are adapted from the Tau Ceti
  library, `TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Manifold`.

-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function
open scoped Manifold Topology ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [IsManifold I ∞ Q] in
/-- The states of motion of the curve `τ ↦ γ (τ +ᵥ t₀)` of time coordinates measured from `t₀`
are those of the trajectory `γ`. -/
lemma curveVelocityLift_comp_vadd (γ : Time → Q) (t₀ : Time) :
    Manifold.curveVelocityLift I (fun τ ↦ γ (τ +ᵥ t₀)) = fun τ ↦ velocity I γ (τ +ᵥ t₀) := by
  funext τ
  rw [Manifold.curveVelocityLift_apply, Manifold.curveVelocity_apply, Time.mfderiv_comp_vadd_apply]
  rfl

/-- Read along the time `σ` measured from `t₀`, the state of motion of `γ` changes at `σ = τ` at the
rate at which it changes at `τ +ᵥ t₀`. -/
lemma hasMFDerivAt_velocity_comp_vadd_of_mdifferentiableAt {γ : Time → Q} {t₀ : Time} {τ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) (τ +ᵥ t₀)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun σ ↦ velocity I γ (σ +ᵥ t₀)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) (τ +ᵥ t₀) (1 : ℝ))) := by
  have h := (Time.hasMFDerivAt_comp_vadd_iff (t₀ := t₀)).2 hγ.hasMFDerivAt
  rw [vadd_vsub] at h
  have e : ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) (τ +ᵥ t₀) (1 : ℝ)) :
      ℝ →L[ℝ] TangentSpace I.tangent (velocity I γ (τ +ᵥ t₀))) =
      mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) (τ +ᵥ t₀) :=
    ContinuousLinearMap.ext_ring (one_smul ℝ _)
  exact (congrArg (HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun σ : ℝ ↦ velocity I γ (σ +ᵥ t₀)) τ)
    e).mpr h

namespace Lagrangian

variable (L : Lagrangian I Q)

/-!

## A. The action

-/

/-- The action of the Lagrangian `L` along the trajectory `γ` from the instant `t₁` to the instant
`t₂`: the integral `∫ L(γ̇)` of `L` over the states of motion of `γ`, in the time measured from
`t₁`. -/
def action (γ : Time → Q) (t₁ t₂ : Time) : ℝ :=
  ∫ τ in (0 : ℝ)..(t₂ -ᵥ t₁), L (velocity I γ (τ +ᵥ t₁))

/-- The action of `L` along `γ` is the action of the autonomous Lagrangian `L` along the curve of
time coordinates of `γ` measured from `t₁`. -/
lemma action_eq_lagrangianAction (γ : Time → Q) (t₁ t₂ : Time) :
    L.action γ t₁ t₂ = Manifold.lagrangianAction I (fun _ ↦ L) (fun τ ↦ γ (τ +ᵥ t₁)) 0
      (t₂ -ᵥ t₁) := by
  rw [Manifold.lagrangianAction_def, curveVelocityLift_comp_vadd]
  rfl

/-- A trajectory `γ` is a stationary point of the action of `L` from `t₁` to `t₂` among `C^n`
variations when, read in the time measured from `t₁`, it is `C^n` between `t₁` and `t₂` and every
`C^n` variation of it with fixed positions at `t₁` and `t₂` leaves the action stationary to first
order. -/
def IsActionStationary (n : WithTop ℕ∞) (γ : Time → Q) (t₁ t₂ : Time) : Prop :=
  Manifold.IsActionStationary I n (fun _ ↦ L) (fun τ ↦ γ (τ +ᵥ t₁)) 0 (t₂ -ᵥ t₁)

/-!

## B. The Euler–Lagrange equations of a curve in coordinates

-/

/-- For a differentiable curve `c` of positions, the Euler–Lagrange equations of its states of
motion at `s` in the tangent-bundle chart at `w₀` are the Euler–Lagrange equations
`d/ds ∂ℓ/∂v (q, q') = ∂ℓ/∂q (q, q')` of its chart curve `q = ψ ∘ c`, where `ψ` is the chart at
`w₀.proj` and `ℓ` is `L` read in the tangent-bundle chart. The equation `q' = v` holds by itself. -/
lemma eulerLagrangeAt_curveVelocityLift_iff {c : ℝ → Q}
    (hc : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ) I c r) {s : ℝ} (w₀ : TangentBundle I Q)
    (hsrc : c s ∈ (extChartAt I w₀.proj).source) :
    L.EulerLagrangeAt w₀ (Manifold.curveVelocityLift I c) s ↔
      HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (c r), u))) (deriv (extChartAt I w₀.proj ∘ c) r))
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ c) s))) (extChartAt I w₀.proj (c s))) s := by
  have hev : ∀ᶠ r in 𝓝 s, extChartAt I.tangent w₀ (Manifold.curveVelocityLift I c r) =
      (extChartAt I w₀.proj (c r), deriv (extChartAt I w₀.proj ∘ c) r) := by
    filter_upwards [(hc s).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source w₀.proj).mem_nhds hsrc)] with r hr
    exact Manifold.extChartAt_tangent_curveVelocityLift (hc r) w₀ hr
  have hq : HasDerivAt (extChartAt I w₀.proj ∘ c) (deriv (extChartAt I w₀.proj ∘ c) s) s := by
    have hψ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I w₀.proj) (c s) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hsrc)
    exact (mdifferentiableAt_iff_differentiableAt.1 (hψ.comp s (hc s))).hasDerivAt
  unfold EulerLagrangeAt
  rw [hev.self_of_nhds]
  refine ⟨fun h ↦ h.2.congr_of_eventuallyEq ?_, fun h ↦ ⟨hq.congr_of_eventuallyEq ?_,
    h.congr_of_eventuallyEq ?_⟩⟩
  · filter_upwards [hev] with r hr
    rw [hr]
  · filter_upwards [hev] with r hr
    rw [hr]
    rfl
  · filter_upwards [hev] with r hr
    rw [hr]

/-!

## C. Hamilton's principle

-/

variable {L}

variable [I.Boundaryless]

/-- Hamilton's principle. A trajectory `γ` which is `C^n` for `2 ≤ n ≤ ∞` is a motion of a regular
Lagrangian `L` exactly when, between any two instants, it is a stationary point of the action of `L`
among `C^n` variations with fixed endpoints. -/
theorem IsRegular.isMotion_iff_forall_isActionStationary (hL : L.IsRegular) {n : WithTop ℕ∞}
    (hn : 2 ≤ n) (hn' : n ≤ ∞) {γ : Time → Q} (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) :
    L.IsMotion γ ↔ ∀ t₁ t₂, L.IsActionStationary n γ t₁ t₂ := by
  have hc : ∀ t₁, ContMDiff 𝓘(ℝ, ℝ) I n (fun τ ↦ γ (τ +ᵥ t₁)) := fun t₁ ↦
    hγ.comp (Time.contMDiff_vadd t₁ n)
  have hc₁ : ∀ t₁ r, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ (τ +ᵥ t₁)) r := fun t₁ r ↦
    ((hc t₁) r).mdifferentiableAt (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hlift : ∀ t₁ r, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun τ ↦ velocity I γ (τ +ᵥ t₁)) r := fun t₁ r ↦ by
    rw [← curveVelocityLift_comp_vadd]
    exact (((hc t₁) r).contMDiffAt_curveVelocityLift (m := 1)
      (le_trans (by norm_num) hn)).mdifferentiableAt one_ne_zero
  have hvel : ∀ t₁ τ, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) (τ +ᵥ t₁) :=
    fun t₁ τ ↦ by
      have h := (hlift t₁ τ).hasMFDerivAt
      rw [← vadd_vsub τ t₁] at h
      exact (Time.hasMFDerivAt_comp_vadd_iff.1 h).mdifferentiableAt
  have hL₂ : ∀ p : ℝ × TangentBundle I Q, ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2
      (uncurry fun _ : ℝ ↦ (L : TangentBundle I Q → ℝ)) p := fun p ↦
    ((L.contMDiff.comp contMDiff_snd).contMDiffAt).of_le
      (by norm_num)
  refine ⟨fun h t₁ t₂ ↦ ?_, fun h t ↦ ?_⟩
  · refine Manifold.isActionStationary_of_forall_eulerLagrange_extChartAt hn hn'
      (fun t _ ↦ hL₂ _) (fun t _ ↦ (hc t₁) t) fun τ _ w₀ hsrc ↦ ?_
    have hLagrange := (L.eulerLagrangeAt_curveVelocityLift_iff (hc₁ t₁) w₀ hsrc).1
    rw [curveVelocityLift_comp_vadd] at hLagrange
    refine hLagrange (L.eulerLagrangeAt_of_hasMFDerivAt (hL _).injective (h (τ +ᵥ t₁)).2
      (hasMFDerivAt_velocity_comp_vadd_of_mdifferentiableAt (hvel t₁ τ)) w₀ ?_)
    have := Manifold.curveVelocityLift_mem_extChartAt_tangent_source (I := I)
      (c := fun τ ↦ γ (τ +ᵥ t₁)) (t := τ) w₀ hsrc
    rwa [curveVelocityLift_comp_vadd] at this
  · obtain ⟨t₁, τ, hτ, rfl⟩ : ∃ t₁ : Time, ∃ τ : ℝ, τ ∈ uIoo (0 : ℝ) 2 ∧ τ +ᵥ t₁ = t :=
      ⟨(-1 : ℝ) +ᵥ t, 1, by rw [uIoo_of_le zero_le_two]; norm_num, by
        rw [vadd_vadd]; norm_num⟩
    refine ⟨hvel t₁ τ, fun W ↦ ?_⟩
    have hs := h t₁ ((2 : ℝ) +ᵥ t₁)
    rw [IsActionStationary, vadd_vsub] at hs
    have hLagrange := (Manifold.isActionStationary_iff_forall_eulerLagrange_extChartAt hn hn'
      (fun t _ ↦ hL₂ _) (fun t _ ↦ (hc t₁) t)).1 hs τ hτ (velocity I γ (τ +ᵥ t₁))
      (mem_extChartAt_source _)
    have hEuler := (L.eulerLagrangeAt_curveVelocityLift_iff (hc₁ t₁) (velocity I γ (τ +ᵥ t₁))
      (mem_extChartAt_source _)).2 hLagrange
    rw [curveVelocityLift_comp_vadd] at hEuler
    exact L.eval₂_lagrangeForm_eq_of_eulerLagrangeAt
      (hasMFDerivAt_velocity_comp_vadd_of_mdifferentiableAt (hvel t₁ τ))
      (mem_extChartAt_source _) hEuler W

end Lagrangian

end ClassicalMechanics.Geometric
