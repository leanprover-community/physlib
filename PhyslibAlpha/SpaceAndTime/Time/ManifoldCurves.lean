/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.SpaceAndTime.Time.ManifoldCurves
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!

# Trajectories in a manifold

A trajectory `γ : Time → M` in a manifold has the same derivative as its coordinate curve
`τ ↦ γ (τ +ᵥ t₀)`.

## i. Overview

The charts of `Time` are the translations `t ↦ t -ᵥ t₀`, whose derivative is one. A trajectory in
a manifold therefore has the same derivative at `t` as the curve `τ ↦ γ (τ +ᵥ t₀)` of real time
coordinates at `t -ᵥ t₀`. This carries results about curves `ℝ → M`, such as integral curves of
vector fields, over to trajectories. A quantity whose rate of change vanishes at every instant is
constant in time.

## ii. Key results

- `Time.hasMFDerivAt_comp_vadd_iff` : a trajectory and its coordinate curve have the same
  derivative.
- `Time.mfderiv_comp_vadd_apply` : a trajectory and its coordinate curve have the same velocity.
- `Time.eq_of_hasMFDerivAt_zero` : a quantity with vanishing rate of change is constant in time.

## iii. Table of contents

- A. The derivative of a time coordinate
- B. Trajectories in a manifold

## iv. References

None.

-/

public section

open scoped Manifold ContDiff

namespace Time

/-!

## A. The derivative of a time coordinate

-/

/-- The coordinate map `τ ↦ τ +ᵥ t₀` from real numbers to instants has derivative one. -/
lemma hasMFDerivAt_vadd (t₀ : Time) (τ : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (· +ᵥ t₀) τ (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨((contMDiff_vadd t₀ 1).continuous).continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ (· +ᵥ t₀) = fun σ ↦ σ - τ := by
    funext σ
    simp [writtenInExtChartAt, vadd_vsub_vadd_cancel_right]
  rw [h]
  exact ((hasFDerivAt_id τ).sub_const τ).hasFDerivWithinAt

/-- The time coordinate `t ↦ t -ᵥ t₀` measured from the origin `t₀` has derivative one. -/
lemma hasMFDerivAt_vsub (t₀ t : Time) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (· -ᵥ t₀) t (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨((contMDiff_vsub t₀ 1).continuous).continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t (· -ᵥ t₀) = fun σ ↦ σ + (t -ᵥ t₀) := by
    funext σ
    exact vadd_vsub_assoc σ t t₀
  rw [h]
  exact ((hasFDerivAt_id _).add_const (t -ᵥ t₀)).hasFDerivWithinAt

/-!

## B. Trajectories in a manifold

-/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A trajectory `γ` has derivative `f'` at `t` exactly when its coordinate curve
`τ ↦ γ (τ +ᵥ t₀)` has derivative `f'` at the coordinate `t -ᵥ t₀` of `t`. -/
lemma hasMFDerivAt_comp_vadd_iff {γ : Time → M} {t₀ t : Time}
    {f' : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I (γ t)} :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ (τ +ᵥ t₀)) (t -ᵥ t₀) f' ↔
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ t f' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.comp t (hasMFDerivAt_vsub t₀ t)
    have hγ : (fun τ ↦ γ (τ +ᵥ t₀)) ∘ (· -ᵥ t₀) = γ := funext fun s ↦ congrArg γ (vsub_vadd s t₀)
    rw [hγ] at h'
    exact h'
  · have h' := (vsub_vadd t t₀).symm ▸ h
    exact h'.comp (t -ᵥ t₀) (hasMFDerivAt_vadd t₀ (t -ᵥ t₀))

/-- A trajectory `γ` and its coordinate curve `τ ↦ γ (τ +ᵥ t₀)` have the same velocity: the
coordinate curve at `τ` moves as `γ` does at `τ +ᵥ t₀`. -/
lemma mfderiv_comp_vadd_apply (γ : Time → M) (t₀ : Time) (τ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun σ ↦ γ (σ +ᵥ t₀)) τ (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I γ (τ +ᵥ t₀) (1 : ℝ) := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (τ +ᵥ t₀)
  · have h' := (hasMFDerivAt_comp_vadd_iff (t₀ := t₀)).2 h.hasMFDerivAt
    rw [vadd_vsub] at h'
    rw [h'.mfderiv]
    rfl
  · have h' : ¬MDifferentiableAt 𝓘(ℝ, ℝ) I (fun σ ↦ γ (σ +ᵥ t₀)) τ := fun hd ↦ by
      have hd' := hd.hasMFDerivAt
      rw [← vadd_vsub τ t₀] at hd'
      exact h (hasMFDerivAt_comp_vadd_iff.1 hd').mdifferentiableAt
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

/-- A quantity `f` whose rate of change vanishes at every instant takes the same value at all
times. -/
lemma eq_of_hasMFDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Time → F} (hf : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f t 0) (t₁ t₂ : Time) :
    f t₁ = f t₂ := by
  have hg : ∀ τ : ℝ, HasFDerivAt (fun σ ↦ f (σ +ᵥ t₁)) (0 : ℝ →L[ℝ] F) τ := fun τ ↦ by
    have h := (hasMFDerivAt_comp_vadd_iff (t₀ := t₁)).2 (hf (τ +ᵥ t₁))
    rw [vadd_vsub] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have h := is_const_of_fderiv_eq_zero (fun τ ↦ (hg τ).differentiableAt)
    (fun τ ↦ (hg τ).fderiv) (t₂ -ᵥ t₁) 0
  rwa [vsub_vadd, zero_vadd, eq_comm] at h

end Time
