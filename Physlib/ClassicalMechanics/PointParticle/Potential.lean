/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.Basic
public import Physlib.ClassicalMechanics.Lagrangian.Basic
public import Physlib.Mathematics.Calculus.Gradient
/-!

# A point particle in a potential

## i. Overview

A point particle of mass `m > 0` moving in a real inner-product space `E` under a smooth potential
`V : E → ℝ` has the Lagrangian `L(q, v) = m ‖v‖² / 2 - V(q)` and the Hamiltonian
`H(p, q) = ‖p‖² / (2 m) + V(q)`. The two are linked by the Legendre transform: the momentum
conjugate to the velocity `v` is `p = ∂L/∂v = m v`, with inverse `v = ∂H/∂p = p / m`, and
`H(p, q) = ⟪p, v⟫ - L(q, v)` when `p = m v`.

Both functions are smooth on the whole of their domains, so the particle is a
`LagrangianSystem` and a `HamiltonianSystem`, in the momentum-first convention `(p, q)` of the
Hamiltonian formulation.

## ii. Key results

- `ParticleInPotential` : the mass and the potential of the particle.
- `ParticleInPotential.toLagrangianSystem`, `ParticleInPotential.toHamiltonianSystem` : the
  particle as a Lagrangian system and as a Hamiltonian system.
- `ParticleInPotential.gradient_lagrangian_velocity` : the conjugate momentum is `p = m v`.
- `ParticleInPotential.gradient_hamiltonian_momentum` : the velocity is `v = p / m`.
- `ParticleInPotential.hamiltonian_eq_legendre` : `H(m v, q) = ⟪m v, v⟫ - L(q, v)`.

## iii. Table of contents

- A. The particle and its Lagrangian and Hamiltonian
- B. The Legendre transform
- C. The Lagrangian and Hamiltonian systems

## iv. References

* Landau and Lifshitz, Mechanics, Section 40. [ref: landau_mechanics]
* Goldstein, Poole and Safko, Classical Mechanics, 3rd edition, Section 8.1.
  [ref: goldstein_classicalmechanics]

-/

@[expose] public section

namespace ClassicalMechanics

open InnerProductSpace
open scoped Manifold ContDiff

/-!

## A. The particle and its Lagrangian and Hamiltonian

-/

/-- A point particle of positive mass `m` in a smooth potential `V` on a real inner-product
  space `E`. -/
structure ParticleInPotential (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The mass of the particle. -/
  m : ℝ
  m_pos : 0 < m
  /-- The potential energy as a function of position. -/
  V : E → ℝ
  contDiff_V : ContDiff ℝ ∞ V

namespace ParticleInPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : ParticleInPotential E)

/-- The mass of the particle is nonzero. -/
lemma m_ne_zero : S.m ≠ 0 := S.m_pos.ne'

/-- The Lagrangian `L(q, v) = m ‖v‖² / 2 - V(q)`. -/
noncomputable def lagrangian (q v : E) : ℝ := S.m / 2 * ⟪v, v⟫_ℝ - S.V q

/-- The Hamiltonian `H(p, q) = ‖p‖² / (2 m) + V(q)`, with the momentum first. -/
noncomputable def hamiltonian (p q : E) : ℝ := 1 / (2 * S.m) * ⟪p, p⟫_ℝ + S.V q

/-!

## B. The Legendre transform

-/

/-- The momentum conjugate to the velocity `v` is `∂L/∂v = m v`. -/
lemma gradient_lagrangian_velocity [CompleteSpace E] (q v : E) :
    gradient (S.lagrangian q ·) v = S.m • v := by
  change gradient (fun v => S.m / 2 * ⟪v, v⟫_ℝ + -S.V q) v = _
  rw [gradient_add_const, gradient_const_mul_inner_self]
  congr 1
  ring

/-- The velocity at momentum `p` is `∂H/∂p = p / m`. -/
lemma gradient_hamiltonian_momentum [CompleteSpace E] (p q : E) :
    gradient (S.hamiltonian · q) p = (1 / S.m) • p := by
  change gradient (fun p => 1 / (2 * S.m) * ⟪p, p⟫_ℝ + S.V q) p = _
  rw [gradient_add_const, gradient_const_mul_inner_self]
  have := S.m_ne_zero
  congr 1
  field_simp

/-- The Hamiltonian is the Legendre transform of the Lagrangian: at the momentum `p = m v`,
  `H(p, q) = ⟪p, v⟫ - L(q, v)`. -/
lemma hamiltonian_eq_legendre (q v : E) :
    S.hamiltonian (S.m • v) q = ⟪S.m • v, v⟫_ℝ - S.lagrangian q v := by
  have := S.m_ne_zero
  simp only [hamiltonian, lagrangian, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp
  ring

/-!

## C. The Lagrangian and Hamiltonian systems

-/

/-- The particle as a Lagrangian system on `E`. -/
noncomputable def toLagrangianSystem : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩ :=
  LagrangianSystem.ofNormedSpace (fun x => S.lagrangian x.2.1 x.2.2) <| by
    refine (ContDiff.contMDiff (f := fun y : E × E => S.lagrangian y.1 y.2) ?_).comp contMDiff_snd
    exact (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)).sub
      (S.contDiff_V.comp contDiff_fst)

/-- The Lagrangian system of the particle has the Lagrangian `L(q, v)` in coordinates. -/
@[simp]
lemma coord_toLagrangianSystem (t₀ : Time) (x : ℝ × E × E) :
    S.toLagrangianSystem.coord t₀ x = S.lagrangian x.2.1 x.2.2 := rfl

/-- The particle as a Hamiltonian system, defined on the whole phase space. -/
noncomputable def toHamiltonianSystem [CompleteSpace E] : HamiltonianSystem 𝓘(ℝ, E) ⟨E⟩ :=
  HamiltonianSystem.ofInnerProductSpace Set.univ isOpen_univ
    (fun x => S.hamiltonian x.2.1 x.2.2) <| by
      refine (ContDiff.contMDiff (f := fun y : E × E => S.hamiltonian y.1 y.2) ?_).comp
        contMDiff_snd |>.contMDiffOn
      exact (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_fst)).add
        (S.contDiff_V.comp contDiff_snd)

/-- Every coordinate state belongs to the domain of the particle's Hamiltonian system. -/
@[simp]
lemma mem_domain_toHamiltonianSystem [CompleteSpace E] (p q : E) :
    PhaseSpace.ofInnerProductSpace p q ∈ S.toHamiltonianSystem.domain :=
  (HamiltonianSystem.mem_domain_ofInnerProductSpace _ _ _ _ p q).mpr (Set.mem_univ _)

/-- The Hamiltonian system of the particle has the Hamiltonian `H(p, q)` in coordinates. -/
@[simp]
lemma toHamiltonianSystem_hamiltonian [CompleteSpace E] (t : Time) (p q : E) :
    S.toHamiltonianSystem.hamiltonian (t, PhaseSpace.ofInnerProductSpace p q) =
      S.hamiltonian p q :=
  HamiltonianSystem.hamiltonian_ofInnerProductSpace _ _ _ _ t p q

end ParticleInPotential

end ClassicalMechanics
