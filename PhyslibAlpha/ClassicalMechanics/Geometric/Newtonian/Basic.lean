/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Force
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CovariantDerivative.Acceleration

/-!

# Newton's law on a configuration manifold

A mass metric on the configuration manifold turns forces into accelerations.

## i. Overview

The masses of a mechanical system define a Riemannian metric on its configuration manifold `Q`,
the mass metric. Its kinetic energy is `½⟨v, v⟩`. The acceleration of a trajectory `γ` is the
covariant derivative `Dγ̇/dt` of its velocity along it for the Levi-Civita connection of the mass
metric. A trajectory is a motion under a force field `F` when it obeys Newton's law
`⟨Dγ̇/dt, w⟩ = F(γ̇)(w)` for every tangent vector `w`. For a system of point masses in Euclidean
space the mass metric is `∑ mᵢ ⟨vᵢ, wᵢ⟩` and Newton's law reads `mᵢ aᵢ = Fᵢ`.

The mass metric is the Riemannian bundle instance on the tangent bundle of `Q`.

## ii. Key results

- `acceleration` : The acceleration `Dγ̇/dt` of a trajectory.
- `ForceField.IsMotion` : Newton's law for a force field.

## iii. Table of contents

- A. Acceleration
- B. Newton's law

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.7
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.7 [ref: MarsdenRatiu1999].

-/

@[expose] public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

/-!

## A. Acceleration

-/

variable (I) in
/-- The acceleration `Dγ̇/dt` of a trajectory `γ` at the instant `t`: the covariant derivative of
its velocity along it for the Levi-Civita connection of the mass metric, in the time measured
from `t`. -/
def acceleration (γ : Time → Q) (t : Time) : TangentSpace I (γ t) :=
  CovariantDerivative.accelerationWithin (CovariantDerivative.leviCivitaConnection I Q)
    (fun τ : ℝ ↦ γ (τ +ᵥ t)) univ 0

/-!

## B. Newton's law

-/

/-- A trajectory `γ` is a motion under the force field `F` when its state of motion changes
differentiably in time and it obeys Newton's law `⟨Dγ̇/dt, w⟩ = F(γ̇)(w)` for every tangent vector
`w` at every instant, where `⟨·, ·⟩` is the mass metric. -/
def ForceField.IsMotion (F : ForceField I Q) (γ : Time → Q) : Prop :=
  ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t ∧
    ∀ w : TangentSpace I (γ t), inner ℝ (acceleration I γ t) w = F (velocity I γ t) w

end ClassicalMechanics.Geometric
