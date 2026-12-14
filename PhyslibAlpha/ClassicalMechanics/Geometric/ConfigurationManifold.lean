/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Tactic.Variable
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.CurveLift
public import PhyslibAlpha.SpaceAndTime.Time.ManifoldCurves

/-!

# The configuration manifold of a mechanical system

The possible positions of a mechanical system form a smooth manifold, its configuration manifold.

## i. Overview

The configuration manifold `Q` of a mechanical system is a smooth manifold modelled on a real
normed space `E`, finite-dimensional for a system with finitely many degrees of freedom. A tangent
vector at a point `q` is a velocity at the position `q`, and the tangent bundle `TQ` is the space
of states of motion, pairs of a position and a velocity. A trajectory `γ : Time → Q` has at each
instant `t` the state of motion `velocity I γ t`, the position `γ t` together with the velocity of
`γ` at `t`.

`ConfigurationManifold I Q` is a `variable_alias` for the instances making `Q` a smooth manifold
modelled on `I`. Writing

```
variable? {Q : Type*} [ConfigurationManifold I Q]
```

inserts the instances `TopologicalSpace Q`, `ChartedSpace H Q` and `IsManifold I ∞ Q`.

## ii. Key results

- `ConfigurationManifold` : The configuration manifold of a mechanical system.
- `velocity` : The state of motion of a trajectory at an instant.
- `mfderiv_proj_mfderiv_velocity` : The state of motion of a trajectory is a second-order curve.
- `curveVelocityLift_comp_vadd` : The states of motion of a trajectory are the velocity lift of
  the trajectory read in the time measured from an instant.
- `hasMFDerivAt_velocity_comp_vadd` : The rate of change of the state of motion, read in the time
  measured from an instant.

## iii. Table of contents

- A. The configuration manifold
- B. The state of motion of a trajectory

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.5
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.1 [ref: MarsdenRatiu1999].

-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-!

## A. The configuration manifold

-/

/-- The configuration manifold of a mechanical system: the instances making `Q` a smooth manifold
modelled on `I`. Its points are the positions of the system. This is a `variable_alias`, to be
used with `variable?`. -/
@[variable_alias]
structure ConfigurationManifold (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q]

/-!

## B. The state of motion of a trajectory

-/

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- The state of motion of a trajectory `γ` at time `t`: the position `γ t` together with the
velocity of `γ` at `t`, as a point of the tangent bundle. -/
noncomputable def velocity (γ : Time → Q) (t : Time) : TangentBundle I Q :=
  ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩

/-- The state of motion of a trajectory at `t` lies over the position at `t`. -/
@[simp]
lemma velocity_proj (γ : Time → Q) (t : Time) : (velocity I γ t).proj = γ t := rfl

variable {I}

/-- The states of motion of the curve `τ ↦ γ (τ +ᵥ t₀)` of time coordinates measured from `t₀`
are those of the trajectory `γ`. -/
lemma curveVelocityLift_comp_vadd (γ : Time → Q) (t₀ : Time) :
    Manifold.curveVelocityLift I (fun τ ↦ γ (τ +ᵥ t₀)) = fun τ ↦ velocity I γ (τ +ᵥ t₀) := by
  funext τ
  rw [Manifold.curveVelocityLift_apply, Manifold.curveVelocity_apply, Time.mfderiv_comp_vadd_apply]
  rfl

/-- Read along the time `σ` measured from `t₀`, the state of motion of `γ` changes at `σ = τ` at the
rate at which it changes at `τ +ᵥ t₀`. -/
lemma hasMFDerivAt_velocity_comp_vadd_of_mdifferentiableAt [IsManifold I 1 Q] {γ : Time → Q}
    {t₀ : Time} {τ : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) (τ +ᵥ t₀)) :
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

/-- Read along the time `τ` measured from `t`, the state of motion of `γ` changes at `τ = 0` at the
rate at which it changes at `t`. -/
lemma hasMFDerivAt_velocity_comp_vadd [IsManifold I 1 Q] {γ : Time → Q} {t : Time}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun τ ↦ velocity I γ (τ +ᵥ t)) (0 : ℝ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ))) := by
  have h := (Time.hasMFDerivAt_comp_vadd_iff (t₀ := t)).2 hγ.hasMFDerivAt
  rw [vsub_self] at h
  have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ)) :
      ℝ →L[ℝ] TangentSpace I.tangent (velocity I γ t)) =
      mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t :=
    ContinuousLinearMap.ext_ring (one_smul ℝ _)
  exact (congrArg (HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun τ : ℝ ↦ velocity I γ (τ +ᵥ t)) (0 : ℝ))
    e).mpr h

/-- The position part of the rate of change of the state of motion of a trajectory is its
velocity: the state of motion of a trajectory is a second-order curve. -/
lemma mfderiv_proj_mfderiv_velocity [IsManifold I 1 Q] {γ : Time → Q} {t : Time}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t) :
    mfderiv I.tangent I (π E (TangentSpace I)) (velocity I γ t)
      (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ)) = (velocity I γ t).2 := by
  have hπ : MDifferentiableAt I.tangent I (π E (TangentSpace I)) (velocity I γ t) :=
    (contMDiff_proj (TangentSpace I) _).mdifferentiableAt one_ne_zero
  have h := congrArg (fun φ ↦ φ (1 : ℝ)) (mfderiv_comp t hπ hγ)
  exact h.symm

end ClassicalMechanics.Geometric
