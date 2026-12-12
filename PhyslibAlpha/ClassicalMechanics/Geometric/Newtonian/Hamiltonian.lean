/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Newtonian.Lagrangian
public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Hyperregular

/-!

# Newton's law and Hamilton's equations

Under a potential force Newton's law is Hamilton's equations of the energy `T + V` on phase space.

## i. Overview

The Legendre map of the kinetic energy `T(v) = ½⟨v, v⟩` lowers the index with the mass metric: it
sends a velocity `v` to the momentum `⟨v, ·⟩`. On every fibre this is the musical isomorphism of
the metric, so the kinetic energy is hyperregular. Subtracting a potential energy `V` keeps it
hyperregular.

Under the force `-dV` a trajectory is therefore a motion in the sense of Newton exactly when its
momentum curve `t ↦ ⟨γ̇(t), ·⟩` solves Hamilton's equations of the Hamiltonian of `T - V`, the total
energy `T + V` read on phase space. This combines Newton's law as the Euler–Lagrange equation of
`T - V` with the equivalence of Lagrange's and Hamilton's equations for hyperregular Lagrangians.

## ii. Key results

- `Lagrangian.isHyperregular_kineticEnergy` : The kinetic energy is hyperregular.
- `ForceField.isMotion_ofPotential_iff_hamiltonian` : Under a potential force Newton's law is
  Hamilton's equations of the total energy.

## iii. Table of contents

- A. Hyperregularity of the kinetic energy
- B. Newton's law is Hamilton's equations

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.7
  [ref: AbrahamMarsden1978].

-/

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

namespace Lagrangian

/-!

## A. Hyperregularity of the kinetic energy

-/

/-- The kinetic energy is hyperregular: its Legendre map `v ↦ ⟨v, ·⟩` is on every fibre the musical
isomorphism of the mass metric. -/
lemma isHyperregular_kineticEnergy : (kineticEnergy I Q).IsHyperregular where
  isRegular := isRegular_kineticEnergy
  bijective_legendre := bijective_legendre_of_forall fun q ↦ by
    -- On the fibre over `q` the momentum is the linear map `u ↦ ⟨u, ·⟩`, which is invertible.
    obtain ⟨e, he⟩ : (ContMDiffNondegenerateMetric.ofRiemannianBundle I Q q).IsInvertible :=
      ContinuousLinearMap.isInvertible_of_pos fun u hu ↦ by
        rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
        exact real_inner_self_pos.2 hu
    have h : (fun u : E ↦ (((kineticEnergy I Q).legendre (TotalSpace.mk' E q u)).2 :
        E →L[ℝ] ℝ)) = e :=
      funext fun u ↦ ContinuousLinearMap.ext fun w ↦
        (legendre_kineticEnergy_snd_apply (TotalSpace.mk' E q u) w).trans
          ((ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I Q q u w).symm.trans
            (by rw [← he]; rfl))
    rw [h]
    exact e.bijective

end Lagrangian

/-!

## B. Newton's law is Hamilton's equations

-/

variable [I.Boundaryless]

/-- Under the force `-dV` of a potential `V` Newton's law is Hamilton's equations: a trajectory `γ`
is a motion in the sense of Newton exactly when its momentum curve `t ↦ ⟨γ̇(t), ·⟩` is a motion of
the Hamiltonian of `T - V`, the total energy `T + V` on phase space. -/
theorem ForceField.isMotion_ofPotential_iff_hamiltonian (V : C^∞⟮I, Q; ℝ⟯) (γ : Time → Q) :
    (ForceField.ofPotential (I := I) V).IsMotion γ ↔
      (Lagrangian.isHyperregular_kineticEnergy.sub_potential V).hamiltonian.IsMotion
        ((Lagrangian.kineticEnergy I Q).legendre ∘ velocity I γ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [isMotion_ofPotential_iff,
    (Lagrangian.isHyperregular_kineticEnergy.sub_potential V).isMotion_iff,
    Lagrangian.legendre_sub_potential]

end ClassicalMechanics.Geometric
