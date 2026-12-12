/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Newtonian.Lagrangian
public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Action

/-!

# The free particle

A free particle on a Riemannian manifold moves along geodesics.

## i. Overview

On a configuration manifold `Q` with a Riemannian metric, a free particle is the Lagrangian system
of the kinetic energy `T(v) = ⟪v, v⟫ / 2`. Its motions are the trajectories without
acceleration, the geodesics of the Levi-Civita connection. This is Newton's law for the zero
force. The kinetic energy is a regular Lagrangian, so by Hamilton's principle the geodesics are
the smooth trajectories along which the action `∫ T` is stationary between any two instants.

## ii. Key results

- `Lagrangian.isMotion_kineticEnergy_iff` : The motions of a free particle are the trajectories
  without acceleration.
- `Lagrangian.isMotion_kineticEnergy_iff_forall_isActionStationary` : The motions of a free
  particle are the smooth trajectories along which the action of the kinetic energy is stationary.

## iii. Table of contents

- A. Free motion is geodesic motion
- B. Geodesics are stationary points of the action

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.7
  [ref: AbrahamMarsden1978].

-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] [I.Boundaryless]

namespace Lagrangian

/-!

## A. Free motion is geodesic motion

-/

/-- The motions of a free particle are the trajectories whose state of motion changes
differentiably and whose acceleration vanishes at every instant: the geodesics. -/
theorem isMotion_kineticEnergy_iff (γ : Time → Q) :
    (kineticEnergy I Q).IsMotion γ ↔
      ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t ∧ acceleration I γ t = 0 := by
  rw [← isMotionWithForce_zero_iff, ← ForceField.isMotion_iff_isMotionWithForce]
  refine forall_congr' fun t ↦ and_congr_right fun _ ↦ ?_
  simp only [ForceField.zero_apply]
  exact ⟨fun h ↦ inner_self_eq_zero.1 ((h _).trans rfl), fun h w ↦ by rw [h, inner_zero_left]; rfl⟩

/-!

## B. Geodesics are stationary points of the action

-/

/-- The motions of a free particle are the smooth trajectories along which the action of the
kinetic energy is stationary between any two instants among smooth variations with fixed
endpoints. -/
theorem isMotion_kineticEnergy_iff_forall_isActionStationary {γ : Time → Q}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    (kineticEnergy I Q).IsMotion γ ↔ ∀ t₁ t₂, (kineticEnergy I Q).IsActionStationary ∞ γ t₁ t₂ :=
  isRegular_kineticEnergy.isMotion_iff_forall_isActionStationary (by norm_num) le_rfl hγ

end Lagrangian

end ClassicalMechanics.Geometric
