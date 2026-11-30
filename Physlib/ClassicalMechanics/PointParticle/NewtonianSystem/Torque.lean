/-
Copyright (c) 2026 Qianli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qianli Ma
-/
module

public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Basic
public import Physlib.Mathematics.Modules.CrossProduct

/-!
# Torque in a Newtonian particle system

External and internal torques about the inertial frame's origin in three dimensions.

## i. Overview

A force contributes the cross product of its target's position and the force vector.
Fixed geometric coordinates express both vectors using the frame's displacement
isometry at time zero. For central internal forces, Newton's third law pairs forces
whose torques are equal and opposite.

## ii. Key results

- `netExternalTorque` sums the torques due to external forces.
- `internalTorque_sum_zero` gives cancellation of central internal torques.
- `sum_torque_eq_netExternalTorque` identifies the total torque under central internal forces.

## iii. Table of contents

- A. External torque
- B. Cancellation of central internal torques

## iv. References

* See the Newtonian-system API map.
-/

@[expose] public noncomputable section

open scoped Classical Matrix

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame

variable (system : NewtonianSystem 3)

/-!
## A. External torque
-/

/-- Fixed geometric components for vectors in the system's inertial frame, using its
displacement isometry at time zero. -/
def spatialCoords : system.Vector ≃L[ℝ] (Fin 3 → ℝ) :=
  (ReferenceFrame.Vector.dispIsometry (frame := system.frame) 0).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ _)

/-- The total external torque about the frame origin, counting every applied external force. -/
def netExternalTorque (t : ℝ) : Fin 3 → ℝ :=
  (system.externalForces.map fun f =>
    system.spatialCoords (f.target.1.pos t) ⨯₃ system.spatialCoords (f.value t)).sum

/-- An empty collection of external forces has zero net external torque. -/
lemma netExternalTorque_eq_zero_of_externalForces_eq_zero
    (hExt : system.externalForces = 0) : system.netExternalTorque = 0 := by
  funext t
  simp [netExternalTorque, hExt]

/-!
## B. Cancellation of central internal torques
-/

/-- A central internal force and its reverse have opposite torques about the frame origin. -/
lemma InternalForce.torque_add_reverse_eq_zero (f : system.InternalForce) (hf : f.Central) (t : ℝ) :
    (system.spatialCoords (f.target.pos t) ⨯₃ system.spatialCoords (f.value t)) +
      (system.spatialCoords (f.reverse.target.pos t) ⨯₃
        system.spatialCoords (f.reverse.value t)) = 0 := by
  have htarget : f.reverse.target = f.source := rfl
  have hvalue : f.reverse.value t = -f.value t := rfl
  obtain ⟨k, hk⟩ := hf t
  rw [htarget, hvalue, map_neg, map_neg, ← sub_eq_add_neg, ← LinearMap.sub_apply,
    ← map_sub, ← map_sub, hk, map_smul, map_smul, cross_self, smul_zero]

/-- Central internal forces make no contribution to the total torque. -/
lemma internalTorque_sum_zero (hcentral : ∀ f : system.InternalForce, f.Central) (t : ℝ) :
    (system.internalForces.map fun f =>
      system.spatialCoords (f.target.1.pos t) ⨯₃ system.spatialCoords (f.value t)).sum = 0 := by
  let torque (f : system.frame.InternalForce system.Particle) :=
    system.spatialCoords (f.target.1.pos t) ⨯₃ system.spatialCoords (f.value t)
  have hreverse (f : system.frame.InternalForce system.Particle) (hf : f ∈ system.internalForces) :
      torque f.reverse = -torque f := by
    let F : system.InternalForce := ⟨f, ⟨0, Multiset.count_pos.mpr hf⟩⟩
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm]
    exact F.torque_add_reverse_eq_zero system (hcentral F) t
  have h : (system.internalForces.map torque).sum = -(system.internalForces.map torque).sum := by
    calc
      _ = ((system.internalForces.map .reverse).map torque).sum :=
        congrArg (fun fs => (fs.map torque).sum) system.newton_third_law.symm
      _ = (system.internalForces.map fun f => -torque f).sum := by
        rw [Multiset.map_map]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun f hf => hreverse f hf)
      _ = _ := Multiset.sum_map_neg
  apply smul_right_injective (Fin 3 → ℝ) (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [smul_zero, two_smul, ← eq_neg_iff_add_eq_zero]
  exact h

/-- The sum of the torques on particles is the external torque when every internal force
acts along the line joining its source and target. -/
lemma sum_torque_eq_netExternalTorque
    (hcentral : ∀ f : system.InternalForce, f.Central) (t : ℝ) :
    ∑ p : system.Particle, system.spatialCoords (p.pos t) ⨯₃
      system.spatialCoords (netForce p system.internalForces system.externalForces t) =
        system.netExternalTorque t := by
  let forces := system.internalForces.map ReferenceFrame.InternalForce.toForce +
    system.externalForces
  let torque (f : system.frame.Force system.Particle) :=
    system.spatialCoords (f.target.1.pos t) ⨯₃ system.spatialCoords (f.value t)
  calc
    _ = ∑ p : system.Particle, ∑ f : forces with f.1.target = p, torque f.1 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [ReferenceFrame.netForce, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro f hf
      have ht := (Finset.mem_filter.mp hf).2
      rw [← ht]
      rfl
    _ = ∑ f : forces, torque f.1 := Finset.sum_fiberwise _ (fun f : forces => f.1.target) _
    _ = (forces.map torque).sum :=
      congrArg Multiset.sum (Multiset.map_univ forces torque)
    _ = system.netExternalTorque t := by
      simp only [forces, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
      have hint : (system.internalForces.map
          (torque ∘ ReferenceFrame.InternalForce.toForce)).sum = 0 :=
        system.internalTorque_sum_zero hcentral t
      rw [hint]
      exact zero_add _

end ClassicalMechanics.PointParticle.NewtonianSystem
